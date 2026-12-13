import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 30b:11. Rabban Shimon ben Gamliel requires household members as well as the first applicant to accept before three associates.
MODEL: For one applicant and one relative count witnesses present at their respective declarations. The ordinary reading requires the first count alone, the stricter one both.
-/
namespace Talmud.HouseholdDeclarationPanel
open Catalog

def test (v : Person) (a b : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (3≤a ∧ 3≤b)

theorem criterion (a b : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» a b ↔ (3-a)+(3-b)=0 := by
  simp [test] at * <;> grind

theorem boundary (a b k : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» (a+k) (b+k) ↔ max (3-a) (3-b)≤k := by
  simp [test] <;> omega

end Talmud.HouseholdDeclarationPanel
