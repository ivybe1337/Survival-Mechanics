import LikelyAllowed
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut n := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`LikelyAllowed).isPrefixOf mod do continue
    for name in data.constNames, info in data.constants do
      if info.isAxiom then throwError "Project axiom {name}"
      unless info.isTheorem do continue
      let axs ← collectAxioms name
      for a in axs do
        unless #[`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "Unexpected axiom {a} in {name}"
      n := n+1
      IO.println s!"{mod}\t{name}\t{axs}"
  IO.println s!"PASS {n} theorem declarations (including generated auxiliaries)"
