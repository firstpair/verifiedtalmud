import VerifiedTalmud.Catalog

namespace Talmud.RevisedMeasure
open Catalog
set_option autoImplicit false

def qualifies (p : Person) (n q : Nat) := p=«rabbi-oshaya» ∧ (q≤n)

theorem revision (n a b : Nat) : (qualifies «rabbi-oshaya» n a ∧ ¬ qualifies «rabbi-oshaya» n b) ↔ a≤n ∧ n<b := by
  unfold qualifies at *
  grind

theorem lost_detail (a b : Nat) (x : a<b) : qualifies «rabbi-oshaya» a a ∧ qualifies «rabbi-oshaya» b a ∧ ¬ qualifies «rabbi-oshaya» a b ∧ qualifies «rabbi-oshaya» b b := by
  unfold qualifies at *
  grind

end Talmud.RevisedMeasure
