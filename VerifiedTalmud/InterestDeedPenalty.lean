import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 30b:13. Rabbi Meir withholds the entire debt on an interest-bearing instrument whereas the Sages allow the principal.
MODEL: Let p be principal and i positive stated interest. Compare sums lost against the face amount, with m and s the amounts withheld by Rabbi Meir and the Sages. No analogy to damages is assumed.
-/
namespace Talmud.InterestDeedPenalty
open Catalog

def test (v : Person) (p i m s : Nat) := v=«rabbi-meir» ∧ (0<i ∧ m=p+i ∧ s=i)

theorem criterion (p i m s : Nat) (h : test «rabbi-meir» p i m s) :
    m-s=p ∧ (m=s ↔ p=0) := by
  simp [test] at * <;> grind

theorem boundary (p i m s x y : Nat) (h : test «rabbi-meir» p i m s) (q : test «rabbi-meir» p (i+x) (m+y) (s+x)) :
    x=y ∧ m-s=m+y-(s+x) := by
  simp [test] at * <;> grind

end Talmud.InterestDeedPenalty
