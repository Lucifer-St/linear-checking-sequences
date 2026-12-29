import HubIdentify
import HubMarkers
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open OpenWalk.Sparse

run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``cancel_path, ``counter_injective, ``window_slice, ``locate_offset,
    ``last_two, ``blind_recovery,
    ``path_succ, ``quiet_data, ``quiet_zeros, ``Quiet.skip, ``Quiet.last,
    ``Headers.of_words, ``Headers.classify, ``Headers.markers,
    ``front_eq, ``Scheme.next_start, ``Scheme.intended, ``Scheme.advance,
    ``terminal_code, ``Scheme.read, ``trial_eq,
    ``name_at, ``Runs.decode, ``recover_layer,
    ``map_injective, ``Scheme.unique_end, ``Scheme.hub_targets,
    ``Scheme.ordinary_target, ``Scheme.main_targets, ``Scheme.identify]
  for decl in declarations do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless permitted.contains ax do
        throwError "{decl} depends on an unexpected axiom: {ax}"
    Lean.logInfo m!"{decl} uses {axioms}"
  Lean.logInfo m!"Audited {declarations.length} declarations"
