import Showcase.S1_SepLogic
import Showcase.S2_Algebra
import Showcase.S3_Model
import Showcase.S4_Programs
import Showcase.S5_VCGen
import Showcase.S6_DataRefinement
import Showcase.S7_OutsideWorld
import Showcase.S8_ZeroPage
import Showcase.S9_CodePointers
import Showcase.S10_Locks
import Showcase.S11_TreeSearch
import Showcase.S11_TreeWriters
import Showcase.S12_Spans
import Showcase.S13_BoundedBuffer
import Showcase.S14_AnyNumber
import Showcase.S15_SLCoupling
import Showcase.S16_CLH
import Showcase.S17_MCS
import Showcase.S18_CLHRefines

/-!
# What the examples rest on

Every declaration of the showcase, and everything of the libraries it uses, rests on no
axioms beyond Lean's own three: `propext`, `Classical.choice` and `Quot.sound`. No `sorry`
(which would show as `sorryAx`) and no `native_decide` (`Lean.ofReduceBool`).
-/

open Lean Elab Command in
/-- Check that every declaration under `Showcase` uses only Lean's standard axioms. -/
elab "#check_showcase_axioms" : command => do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut ok := true
  for (name, _) in env.constants.toList do
    unless (`Showcase).isPrefixOf name && !name.isInternal do continue
    n := n + 1
    let axs ← liftCoreM <| collectAxioms name
    for ax in axs do
      unless allowed.contains ax do
        logError m!"{name} depends on {ax}"
        ok := false
  if ok then logInfo m!"{n} declarations, using only propext, Classical.choice and Quot.sound"

/-- info: 1538 declarations, using only propext, Classical.choice and Quot.sound -/
#guard_msgs in
#check_showcase_axioms
