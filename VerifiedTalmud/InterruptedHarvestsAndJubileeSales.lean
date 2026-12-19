import VerifiedTalmud.Catalog
/-! 29b:10. Model the cited baraita for a buyer who has begun enjoying produce. For up to two years already consumed the remaining allowance restores exactly two, including the stated one plus one case. Rav can recognize a sale that immediately exits the buyer’s hands. The buyer never entered for produce, so no unpaid years carry forward. -/
namespace Talmud.InterruptedHarvestsAndJubileeSales
open Catalog

def words : List String := ["ואי", "איזדבוני", "מיזבנה", "תיקום", "ברשותיה", "עד", "בתר", "יובל", "ובתר", "יובל", "ניכליה", "שני", "תבואות", "וניהדרה", "מי", "לא", "תניא", "אכלה", "שנה", "אחת", "לפני", "היובל", "משלימין", "לו", "שנה", "אחרת", "אחר", "היובל", "התם", "נחית", "לאכילה", "הכא", "לא", "נחית", "לאכילה"]

def context29bp9 : List String := ["ובשנת", "היובל", "עצמה", "לא", "ימכור", "ואם", "מכר", "אינה", "מכורה", "אמר", "לך", "רב", "אינה", "מכורה", "למספר", "שני", "תבואות", "אבל", "מכורה", "היא", "ויוצאה"]
def afterJubilee (entered : Bool) (years : Nat) := if entered then 2-years else 0
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context29bp9.drop 9).take 3 = ["אמר", "לך", "רב"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 3).take 5 = ["תיקום", "ברשותיה", "עד", "בתר", "יובל"] ∧
     (words.drop 17).take 11 = ["אכלה", "שנה", "אחת", "לפני", "היובל", "משלימין", "לו", "שנה", "אחרת", "אחר", "היובל"]) ∧
    (n ≤ 2 → n + afterJubilee true n = 2 ∧ afterJubilee true 1 = 1) := by
  refine ⟨by decide, ?_⟩
  simp [afterJubilee]
  omega

theorem consequence (n : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 28).take 7 = ["התם", "נחית", "לאכילה", "הכא", "לא", "נחית", "לאכילה"]) ∧
    (((context29bp9.drop 17).take 4 = ["אבל", "מכורה", "היא", "ויוצאה"]) ∧ (afterJubilee false 0 = 0 ∧ (afterJubilee true n ≠ afterJubilee false 0 ↔ n < 2))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [afterJubilee]
  omega

end Talmud.InterruptedHarvestsAndJubileeSales
