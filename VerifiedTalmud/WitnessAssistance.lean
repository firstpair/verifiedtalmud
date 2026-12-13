import VerifiedTalmud.Catalog
/-! 19b:1–3. SOURCE the two accommodations are separated in the reconstructed teaching. MODELING only the reading and signing conditions. -/
namespace Talmud.WitnessAssistance
open Catalog

def ready (p : Person) (divorce reads signs heard stencil : Prop) :=
  p = «rabban-shimon-b-gamliel-(ii)» ∧ (reads ∨ divorce ∧ heard) ∧ (signs ∨ divorce ∧ stencil)

theorem otherDocuments (r s h t : Prop) : ready «rabban-shimon-b-gamliel-(ii)» False r s h t ↔ r ∧ s := by
  simp [ready]

theorem gain (r s h t : Prop) :
    ready «rabban-shimon-b-gamliel-(ii)» True r s h t ∧ ¬ ready «rabban-shimon-b-gamliel-(ii)» False r s h t ↔
    (¬ r ∨ ¬ s) ∧ (¬ r → h) ∧ (¬ s → t) := by
  simp [ready]
  grind

theorem independent (h t : Prop) : ready «rabban-shimon-b-gamliel-(ii)» True False False h t ↔ h ∧ t := by
  simp [ready]

end Talmud.WitnessAssistance
