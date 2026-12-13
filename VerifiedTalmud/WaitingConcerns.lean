import VerifiedTalmud.Catalog

namespace Talmud.WaitingConcerns
open Catalog
set_option autoImplicit false

def concerns (p : Person) (g c : Prop) := p=«rabbi-yose-b-chalafta» ∧ (g ∨ c)

theorem distinguish (g c : Prop) : ((concerns «rabbi-yose-b-chalafta» g c ↔ g) ∧ ¬(concerns «rabbi-yose-b-chalafta» g c ↔ c)) ↔ g ∧ ¬c := by
  unfold concerns at *
  grind

theorem agreement (g c : Prop) : ((concerns «rabbi-yose-b-chalafta» g c ↔ g) ∧ (concerns «rabbi-yose-b-chalafta» g c ↔ c)) ↔ (g ↔ c) := by
  unfold concerns at *
  grind

end Talmud.WaitingConcerns
