import VerifiedTalmud.Catalog

namespace Talmud.RedemptionEgg
open Catalog
set_option autoImplicit false

def separates (p : Person) (f u : Nat) := p=«rabbi-yose-b-chalafta» ∧ f<u

theorem cross (f u d : Nat) (h : separates «rabbi-yose-b-chalafta» f u) : ¬separates «rabbi-yose-b-chalafta» (f+d) u ↔ u-f≤d := by
  unfold separates at *
  grind

theorem both (f g u : Nat) (h : separates «rabbi-yose-b-chalafta» f u) (j : ¬separates «rabbi-yose-b-chalafta» g u) : f<g ∧ ¬separates «rabbi-yose-b-chalafta» (f+g) u := by
  unfold separates at *
  grind

end Talmud.RedemptionEgg
