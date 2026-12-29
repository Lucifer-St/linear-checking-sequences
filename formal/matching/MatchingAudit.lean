import MatchingExample
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open MatchingSwitch

run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``Switch.move_false, ``Trial.offset_step, ``Trial.restart, ``EvenVisits.stretch,
    ``EvenVisits.exit, ``Switch.exchange, ``switched_path, ``same_output,
    ``Switch.same_offset, ``offsets_agree, ``potential, ``gradient_of_no_join,
    ``join_of_nongradient, ``mate_of_join, ``recover_pair, ``recover_matching,
    ``Hom.path, ``no_hom_to_original, ``no_hom_of_different_matchings, ``realizations,
    ``Example.support, ``Example.compatible, ``Example.visits,
    ``Example.admissible, ``Example.adjacent_join]
  for decl in declarations do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless permitted.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
    Lean.logInfo m!"{decl} uses {axioms}"
  Lean.logInfo m!"Audited {declarations.length} declarations"
