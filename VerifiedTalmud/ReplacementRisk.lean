import VerifiedTalmud.Catalog

namespace Talmud.ReplacementRisk
open Catalog

/- SOURCE: Megillah 27a:12–13.
MODELING: Compare the categorical reading of the reported ban with its proposed negligence-based restriction. Ready means already written and available for redemption. No final answer is inferred. -/

def report (p : Person) (sale : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ ¬sale

def narrow (ready : Prop) (sale : Prop) := ¬ready → ¬sale

theorem whenTheProofWorks (ready : Prop) (sale : Prop) : ¬ready → (report «rabban-shimon-b-gamliel-(ii)» sale ↔ narrow ready sale) := by
  unfold report narrow at *
  grind

theorem undecidedCase (ready : Prop) (sale : Prop) : (narrow ready sale ∧ narrow ready (¬sale)) ↔ ready := by
  unfold narrow at *
  grind

end Talmud.ReplacementRisk
