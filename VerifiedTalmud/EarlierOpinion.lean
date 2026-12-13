import VerifiedTalmud.Catalog

namespace Talmud.EarlierOpinion
open Catalog
set_option autoImplicit false

def timing (p : Person) (f b : Prop) := p=«rabbi-shimon-b-menasya» ∧ (¬f ∨ b)

theorem distinguish (f b : Prop) : (timing «rabbi-shimon-b-menasya» f b ∧ ¬timing «rabbi-shimon-b-menasya» True b) ↔ ¬f ∧ ¬b := by
  unfold timing at *
  grind

theorem prior (b : Prop) : (timing «rabbi-shimon-b-menasya» True b ↔ timing «rabbi-shimon-b-menasya» False b) ↔ b := by
  unfold timing at *
  grind

end Talmud.EarlierOpinion
