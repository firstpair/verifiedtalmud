import VerifiedTalmud.Catalog

namespace Talmud.SanctuaryDirection
open Catalog
set_option autoImplicit false

def route (p : Person) (e o t : Nat) := p=«rabbi-akiva» ∧ (e≤t ∧ t<o)

theorem interval (e o t : Nat) (h : route «rabbi-akiva» e o t) : e<o ∧ ¬ route «rabbi-akiva» e o o ∧ route «rabbi-akiva» e o e := by
  unfold route at *
  grind

theorem crossing (e o t k : Nat) (x : route «rabbi-akiva» e o t) : ¬ route «rabbi-akiva» e o (t+k) ↔ o-t≤k := by
  unfold route at *
  grind

end Talmud.SanctuaryDirection
