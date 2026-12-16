import VerifiedTalmud.Catalog
/-! 39a:6. For the transfer of Sabbatical-Year proceeds described here use a fixed unit cost per meal. The price of exactly three meals meets the bound and one further monetary unit exceeds it. The aligned account applies the remedy after transfer beyond the limit. The buyer declares an exchange of sanctity onto produce at home. Model only the trigger. -/
namespace Talmud.TheProceedsOfThreeMeals
open Catalog

def words : List String := ["לפי", "שאין", "מוסרין", "דמי", "פירות", "שביעית", "לעם", "הארץ", "דתניא", "אין", "מוסרין", "דמי", "פירות", "שביעית", "לעם", "הארץ", "יותר", "ממזון", "שלש", "סעודות", "ואם", "מסר", "יאמר", "הרי", "מעות", "הללו", "יהו", "מחוללין", "על", "פירות", "שיש", "לי", "בתוך", "ביתי"]

abbrev within914 (cost paid : Nat) := paid ≤ 3 * cost
abbrev redeem914 (cost paid : Nat) := 3 * cost < paid

theorem textualCase (cost : Nat) :
    ((words.drop 9).take 11 = ["אין", "מוסרין", "דמי", "פירות", "שביעית", "לעם", "הארץ", "יותר", "ממזון", "שלש", "סעודות"]) ∧
    (within914 cost (3*cost) ∧ ¬ within914 cost (3*cost+1)) := by
  refine ⟨by decide, ?_⟩
  unfold within914
  omega

theorem consequence (cost paid : Nat) :
    ((words.drop 20).take 14 = ["ואם", "מסר", "יאמר", "הרי", "מעות", "הללו", "יהו", "מחוללין", "על", "פירות", "שיש", "לי", "בתוך", "ביתי"]) ∧
    (redeem914 cost paid ↔ ¬ within914 cost paid) := by
  refine ⟨by decide, ?_⟩
  unfold redeem914 within914
  omega

end Talmud.TheProceedsOfThreeMeals
