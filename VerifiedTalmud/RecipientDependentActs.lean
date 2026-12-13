import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 95a:1. Rabbi Shimon ben Elazar distinguishes self-application from work for another in each of the three listed acts.
MODEL: Count instances of the three acts for others by x and self by y, with n total instances. Count cases matching the liability classification c without inferring the number of offerings.
-/
namespace Talmud.RecipientDependentActs
open Catalog

def test (v : Person) (x y n c : Nat) := v=«rabbi-shimon-b-elazar» ∧ (x+y=n ∧ c=x)

theorem criterion (x y n c : Nat) (q : test «rabbi-shimon-b-elazar» x y n c) :
    c≤n ∧ n-c=y ∧ (n=c ↔ y=0) := by
  simp [test] at * <;> grind

theorem boundary (x y n c k : Nat) (q : test «rabbi-shimon-b-elazar» x y n c) (h : k≤y) :
    test «rabbi-shimon-b-elazar» (x+k) (y-k) n (c+k) ∧ (c+k=n ↔ y=k) := by
  simp [test] at * <;> grind

end Talmud.RecipientDependentActs
