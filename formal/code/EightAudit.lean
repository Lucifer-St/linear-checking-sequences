import Eight
import Lean.Elab.Command
import Lean.Util.CollectAxioms

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let thms := [
    ``Eight.sizes, ``Eight.count_words, ``Eight.check_ordinary, ``Eight.check_special,
    ``Eight.ordinary_entry, ``Eight.read_ordinary, ``Eight.read_special,
    ``Eight.unique_pair, ``Eight.separated, ``Eight.minimum_attained]
  for decl in thms do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{decl} depends on an unexpected axiom: {ax}"
    Lean.logInfo m!"{decl} uses {axioms}"
  Lean.logInfo m!"Audited {thms.length} declarations"
