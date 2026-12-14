import VerifiedTalmud.Catalog

namespace Talmud.SingularLoaf
open Catalog

/- SOURCE: Menachot 76b:2–3.
MODELING: Test Pappa's proposed necessity of singular spelling for an effective reduction in loaf count. Reduced means a reduction suffices in the particular offering. Keep the traditions separate. -/

def criterion (p : Person) (singular : Prop) (reduced : Prop) := p=«rav-pappa» ∧ (reduced → singular)

def thanks (p : Person) (singular : Prop) (reduced : Prop) := p=«shmuel-(amora)» ∧ reduced ∧ ¬singular

theorem countercase (singular : Prop) (reduced : Prop) : thanks «shmuel-(amora)» singular reduced → ¬criterion «rav-pappa» singular reduced := by
  unfold criterion thanks at *
  grind

theorem exceptionNeeded (singular : Prop) (reduced : Prop) : thanks «shmuel-(amora)» singular reduced → ∀ exceptionCase : Prop, (reduced → singular ∨ exceptionCase) ↔ exceptionCase := by
  unfold thanks at *
  grind

end Talmud.SingularLoaf
