import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 8b:16. Rabbi Yohanan links withheld rain to unfulfilled public charity promises.
MODEL: Read this homily as a necessary condition, not a prediction. Model two publicly promised amounts and actual contributions, treating any positive individual shortfall as nonfulfillment.
-/
namespace Talmud.PublicPledgeShortfall
open Catalog

def test (v : Person) (r : Prop) (a b c d : Nat) := v=«rabbi-yochanan-b-napacha» ∧ ((r → c<a ∨ d<b))

theorem criterion (a b c d : Nat) :
    ¬test «rabbi-yochanan-b-napacha» True a b c d ↔ (a-c)+(b-d)=0 := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (h : c<a) (q : a+b≤c+d) :
    test «rabbi-yochanan-b-napacha» True a b c d ∧ b+(a-c)≤d ∧ test «rabbi-yochanan-b-napacha» False a b c d := by
  simp [test] at * <;> grind

end Talmud.PublicPledgeShortfall
