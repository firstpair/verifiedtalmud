import VerifiedTalmud.Catalog

namespace Talmud.NegligentImpurity
open Catalog
set_option autoImplicit false

def ruling (p : Person) (i c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (i ↔ c)

theorem baseline (i c : Prop) (h : ruling «rabbi-yochanan-b-napacha» i c) : (¬c ↔ ¬i) ∧ ((True ↔ c) ↔ i) := by
  unfold ruling at *
  grind

theorem distinguish (i c : Prop) (h : ruling «rabbi-yochanan-b-napacha» i c) : ((False ↔ c) ↔ ¬i) ∧ ¬((False ↔ c) ↔ (True ↔ c)) := by
  unfold ruling at *
  grind

end Talmud.NegligentImpurity
