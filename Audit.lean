import PureEmbeddings
import Lean.Util.CollectAxioms

/-! Print the public signatures, then check every declaration of the project:
the build fails if any proof depends on an axiom other than the three standard
ones, in particular on `sorryAx`. -/
#check PureEmbeddings.theoremA
#check PureEmbeddings.theoremB
#check PureEmbeddings.Groups.theoremC
#check PureEmbeddings.theoremD
#check PureEmbeddings.kostana_answer
#print axioms PureEmbeddings.theoremA
#print axioms PureEmbeddings.theoremB
#print axioms PureEmbeddings.Groups.theoremC
#print axioms PureEmbeddings.theoremD
#print axioms PureEmbeddings.kostana_answer
#print axioms PureEmbeddings.countable_dichotomy
#print axioms PureEmbeddings.extension_iff
#print axioms PureEmbeddings.PrimeAntichain.lower
#print axioms PureEmbeddings.SupportedModules.supported_pureInjective

open Lean in
run_cmd do
  let env ← getEnv
  let mut targets : Array Name := #[]
  for (n, _) in env.constants do
    if `PureEmbeddings |>.isPrefixOf n then
      targets := targets.push n
  let (_, s) := ((targets.forM CollectAxioms.collect).run env).run {}
  logInfo m!"{targets.size} declarations; axioms: {s.axioms}"
  for a in s.axioms do
    unless #[`propext, `Quot.sound, `Classical.choice].contains a do
      throwError m!"Unexpected proof dependency {a}"
