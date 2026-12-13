import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 34b:8. Hillel’s prosbol is listed for public benefit alongside signatures on a bill of divorce.
MODEL: Follow the English description of preserving otherwise remitted debts. Partition the total between protected and unprotected balances, ignoring enforcement.
-/
namespace Talmud.ProsbolSurvivalBalance
open Catalog

def test (v : Person) (p u t r : Nat) := v=«hillel» ∧ (t=p+u ∧ r=p)

theorem criterion (p u t r : Nat) (q : test «hillel» p u t r) :
    t-r=u ∧ (r=t ↔ u=0) := by
  simp [test] at * <;> grind

theorem boundary (p u t r k : Nat) (q : test «hillel» p u t r) (h : k≤u) :
    test «hillel» (p+k) (u-k) t (r+k) ∧ r+k≤t := by
  simp [test] at * <;> grind

end Talmud.ProsbolSurvivalBalance
