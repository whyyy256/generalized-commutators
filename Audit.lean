import Commutators
import Lean.Util.CollectAxioms

/- Check the transitive dependencies of each exported GC theorem.
   This includes the auxiliary lemmas used in its proof. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if (`GC).isPrefixOf name && (info.isTheorem || info.isAxiom) then
      count := count + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} depends on {ax}"
  if count == 0 then throwError "No GC theorems found"
  logInfo m!"Checked {count} GC declarations. All axioms are in {allowed}."
