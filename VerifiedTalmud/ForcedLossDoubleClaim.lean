import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 8:1:8. Rabbi Yudan asks whether double restitution can arise on a claim of unavoidable theft.
MODEL: Compare the proposed double schedule with the cited denial of double liability for the paid keeper and renter. Use the increment above principal, not an assertion that principal is due. Do not resolve the later competing arguments.
-/
namespace Talmud.ForcedLossDoubleClaim
open Catalog

def test (v : Person) (d : Prop) (p x : Nat) := v=«rabbi-yudan» ∧ ((d ∧ x=p) ∨ (¬d ∧ x=0))

theorem criterion (p x : Nat) :
    test «rabbi-yudan» True p x ∧ test «rabbi-yudan» False p x ↔ p=0 ∧ x=0 := by
  simp [test] at * <;> grind

theorem boundary (p x y : Nat) (h : test «rabbi-yudan» True p x) (k : test «rabbi-yudan» False p y) :
    (p+x)-(p+y)=p ∧ (p+y<p+x ↔ 0<p) := by
  simp [test] at * <;> omega

end Talmud.ForcedLossDoubleClaim
