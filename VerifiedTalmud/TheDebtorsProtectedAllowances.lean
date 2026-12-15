import VerifiedTalmud.Catalog
/-! 23b:12. Record food in person-days and clothing in person-months. The two units are independent. Compare the personal allowance with a hypothetical equal allowance per family member. -/
namespace Talmud.TheDebtorsProtectedAllowances
open Catalog

def words : List String := ["מתני׳", "אע\"פ", "שאמרו", "חייבי", "ערכין", "ממשכנין", "אותו", "נותנין", "לו", "מזון", "שלשים", "יום", "וכסות", "שנים", "עשר", "חדש", "מטה", "מוצעת", "וסנדליו", "ותפליו", "לו", "אבל", "לא", "לאשתו", "ולבניו"]

abbrev reserve (dependents : Nat) (includeFamily : Bool) := let persons := if includeFamily then dependents+1 else 1; (30*persons,12*persons)

theorem textualCase (n : Nat) :
    ((words.drop 7).take 9 = ["נותנין", "לו", "מזון", "שלשים", "יום", "וכסות", "שנים", "עשר", "חדש"]) ∧
    (reserve n false = (30,12)) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    ((words.drop 20).take 5 = ["לו", "אבל", "לא", "לאשתו", "ולבניו"]) ∧
    (reserve n false ≠ reserve n true ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [reserve] <;> omega

end Talmud.TheDebtorsProtectedAllowances
