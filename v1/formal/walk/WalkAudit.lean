import BitSchedule
import SharpTail
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open AffineEnergy OpenWalk

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let affine := [
    ``white_expand, ``black_expand, ``decompose, ``energy_eq,
    ``squares_zero_iff, ``energy_zero_iff, ``transfer, ``affine_unique,
    ``nextA_of_ports, ``nextB_of_ports, ``nextC_of_ports,
    ``Alignment.matchA, ``Alignment.matchB, ``Alignment.matchC,
    ``views_of_alignments, ``transfer_aligned,
    ``Named.System.pairings, ``Named.pull_system, ``Named.pull_views, ``Named.pull_zero,
    ``Named.recover_rows, ``Named.named_rigidity]
  let walk := [
    ``path_add, ``Record.identifies, ``recover, ``Lock.closed, ``Lock.surjective, ``Lock.perm,
    ``Lock.wordIso, ``Observed.wordIso, ``observed_rigidity,
    ``zero_prefix, ``zero_lock, ``ZeroIso.path, ``ZeroIso.locate, ``ZeroIso.replay, ``identify,
    ``Layers.attempt_eq, ``Decoded.observed, ``Layers.recover_main, ``Layers.identify,
    ``SharpTail.tight,
    ``Machine.after_append, ``Machine.after_zeros, ``Machine.out_length, ``Machine.out_append,
    ``split_out, ``ZeroIso.zeros_out, ``Layout.same_code, ``Layout.land, ``Layers.extra_mem,
    ``Layers.beta_mem, ``Layout.read_tail, ``Layout.read_segment, ``Layout.advance,
    ``Plan.shift_pos, ``Covers.shift, ``Layers.action_perm, ``Layout.run_pos,
    ``Runs.decoded, ``Runs.visits, ``Layout.identify]
  for decl in affine ++ walk do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{decl} depends on an unexpected axiom: {ax}"
    Lean.logInfo m!"{decl} uses {axioms}"
  Lean.logInfo m!"Audited {affine.length} affine and {walk.length} walk declarations"
