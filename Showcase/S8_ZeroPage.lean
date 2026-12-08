import RGAlgebra
import SepRG

/-!
# 8. A real loop, beside a device

Everything together, on a loop from real code: the one that clears a 6502's zero page at reset
(as in Pinobatch's NROM template),

```text
C02A  95 00    STA $00,X
C02C  E8       INX
C02D  D0 FB    BNE $C02A
```

store the accumulator at the index, step the index, and go round until it wraps to zero.

* **The program** is ordinary code in `Comp` (S4): a `repeat` loop over the machine's state,
  each instruction a load or a store, a store being one step of the program with the device
  free to act around it.
* **Its specification** is in separation logic (S1, S4): from zero in the accumulator and the
  index, the zero page ends cleared, beside any frame. It owns the registers it uses and the
  zero page, and nothing else: the device's register is in no assertion of it.
* **The environment** is a device. It may change its own register and nothing of the
  processor's, so the processor relies on its part of the machine staying put (S2); the frames
  are what the device leaves alone.
* **The loop** has no counter of its own: its progress is the index register. So it is proved by
  `rg_vcgen` with an invariant indexed by `k`, the rounds left, with `0 < k ≤ 256`.
* **The device is a thread too**, bumping its register, and the two run in parallel. Each relies
  only on its own cells staying put, and the other's moves keep them, because the preconditions
  separate the two footprints. No independence of the lenses is stated.

Left to the user: the loop's invariant, two values (where the bound starts, `256`, and the next
one, `k - 1`), and arithmetic on the bytes cleared.

Reading the statements: `x ↦ₐ v` says the register or memory `x` holds `v`, `*` is separating
conjunction and `⌜φ⌝` a pure fact (S1); `embed` takes an assertion to the states it describes
(S1). `lensFixed l` is the rely that the environment leaves `l` alone, `lensMoves l anyMove` the
steps changing only `l`, and the member at a frame `R` relies on the environment also keeping
`R` (`frameRely`, S4).
-/

namespace Showcase.ZeroPage

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg Optics PointedResource

/-! ### The machine -/

/-- The processor: the accumulator, the index register and the zero page. -/
structure Cpu where
  a : ℕ
  x : ℕ
  zp : ℕ → ℕ

/-- The machine: the processor, and a device with one register. -/
abbrev Machine := Cpu × ℕ

/-- The processor's part of the machine. -/
abbrev cpuL : LawfulLens Machine Cpu := fstLens Cpu ℕ

/-- The device's register. -/
abbrev devL : LawfulLens Machine ℕ := sndLens Cpu ℕ

/-- The accumulator. -/
abbrev aL : LawfulLens Machine ℕ := lensComp cpuL
  { get := Cpu.a, set := fun s v => { s with a := v },
    get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl }

/-- The index register. -/
abbrev xL : LawfulLens Machine ℕ := lensComp cpuL
  { get := Cpu.x, set := fun s v => { s with x := v },
    get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl }

/-- The zero page. -/
abbrev zpL : LawfulLens Machine (ℕ → ℕ) := lensComp cpuL
  { get := Cpu.zp, set := fun s v => { s with zp := v },
    get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl }

/-- What the loop does to the machine: move the index and the zero page, any way. -/
abbrev CpuMoves : Set (Machine × Machine) := lensMoves xL anyMove ∪ lensMoves zpL anyMove

/-! ### The loop -/

section Loop

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Machine)] [SyncSteps C Machine]

/-- `STA $00,X; INX; BNE`. -/
noncomputable def clearZp : Comp C Unit := do
  repeat
    let x ← load xL
    let a ← load aL
    storeWith zpL fun z => Function.update z x a
    storeWith xL fun x => (x + 1) % 256
    if (← load xL) = 0 then break

/-- The zero page with its first `n` bytes cleared. -/
def cleared (n : ℕ) (z : ℕ → ℕ) (i : ℕ) : ℕ := if i < n then 0 else z i

theorem cleared_zero (z : ℕ → ℕ) : cleared 0 z = z := by
  funext i
  simp [cleared]

theorem update_cleared (n : ℕ) (z : ℕ → ℕ) :
    Function.update (cleared n z) n 0 = cleared (n + 1) z := by
  funext i
  by_cases h : i = n
  · subst h
    simp [cleared]
  · rw [Function.update_of_ne h]
    simp only [cleared]
    split_ifs <;> omega

/-- From zero in the accumulator and the index, the zero page is cleared, beside any frame the
device keeps, while the device changes only its register. The invariant: with `k` rounds left,
the index is `256 - k` and the bytes below it are cleared. -/
@[rg_spec]
theorem clearZp_sl (z : ℕ → ℕ) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed cpuL) R) CpuMoves
      (embed ((aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ z) * R)) (clearZp : Comp C Unit)
      fun _ => embed ((aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ cleared 256 z) * R) := by
  unfold clearZp
  -- The loop's annotation: the invariant with `k` rounds left, and what holds at `break`.
  rg_vcgen [⟨fun k _ => ⌜0 < k ∧ k ≤ 256⌝ * (aL ↦ₐ 0) * (xL ↦ₐ (256 - k)) *
      (zpL ↦ₐ cleared (256 - k) z),
    fun _ => (aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ cleared 256 z)⟩]
  -- Two values: the bound the loop starts at, and the next one after a round.
  case hle.refine_1 => exact 256
  case isFalse.refine_1 => exact k - 1
  -- Then arithmetic: the bounds, and the bytes cleared.
  all_goals first
    | omega
    | rfl
    | exact (cleared_zero z).symm
    -- The last round clears the last byte.
    | (obtain rfl : k = 1
       · omega
       exact update_cleared 255 z)
    | (rw [update_cleared]
       congr 1
       omega)

end Loop

/-! ### Beside the device -/

section Device

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Machine)] [SyncSteps C Machine]

/-- The device: it bumps its register, twice. -/
noncomputable def device : Comp C Unit := do
  storeWith devL (· + 1)
  storeWith devL (· + 1)

/-- The device owns its register, and relies on the processor leaving it alone. -/
@[rg_spec]
theorem device_sl (d : ℕ) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed devL) R) (lensMoves devL anyMove)
      (embed ((devL ↦ₐ d) * R)) (device : Comp C Unit)
      fun _ => embed ((devL ↦ₐ (d + 2)) * R) := by
  unfold device
  rg_vcgen

variable [InfiniteSync C Machine]

/-- The processor and the device, in parallel, from the processor's cells beside the device's
register: each ends in its postcondition, and the frame is kept. -/
theorem system_sl (z : ℕ → ℕ) (d : ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal Machine) Set.univ
      (embed ((aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ z) * (devL ↦ₐ d) * R))
      (Comp.par clearZp device : Comp C (Unit × Unit))
      fun _ => embed ((aL ↦ₐ 0) * (xL ↦ₐ 0) * (zpL ↦ₐ cleared 256 z) * (devL ↦ₐ (d + 2)) *
        R) := by
  rg_vcgen

end Device

end Showcase.ZeroPage
