import VerifiedTalmud.Catalog

namespace Talmud.TissueRelevance
open Catalog
set_option autoImplicit false

def test (p : Person) (n t : Nat) (a b : Prop) := p=«rav» ∧ ((n<2*t → (a ↔ b)))

theorem difference (n t : Nat) (a b : Prop) (h : test «rav» n t a b) (e : ¬(a ↔ b)) : t≤n-t := by
  unfold test at *
  grind

theorem tie : test «rav» 10 5 True False ∧ test «rav» 10 5 True True := by
  unfold test at *
  grind

end Talmud.TissueRelevance
