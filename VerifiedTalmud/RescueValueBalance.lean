import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 81b:22-23. Rabbi Yishmael describes saving honey or flax while recovering the sacrificed goods’ value.
MODEL: Assume the rescued value covers compensation and there are no further costs. Keep reimbursement distinct from profit.
-/
namespace Talmud.RescueValueBalance
open Catalog

def test (v : Person) (h l r : Nat) := v=«rabbi-yishmael-b-yohanan-b-berokah» ∧ (h=l+r)

theorem criterion (h l r : Nat) (h1 : test «rabbi-yishmael-b-yohanan-b-berokah» h l r) :
    (0<r ↔ l<h) ∧ (r<l ↔ h<2*l) := by
  simp [test] at * <;> grind

theorem boundary (h l r k : Nat) (p : test «rabbi-yishmael-b-yohanan-b-berokah» h l r) :
    test «rabbi-yishmael-b-yohanan-b-berokah» h (l+k) (r-k) ↔ k≤r := by
  simp [test] at * <;> grind

end Talmud.RescueValueBalance
