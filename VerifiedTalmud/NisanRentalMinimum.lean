import VerifiedTalmud.Catalog
/-! 7b:3–4. Assume the lease says “this year.” Compare the suggested single day with the stated thirty-day minimum. Count the day of entry. Moving entry back one day changes the minimum-duration result in exactly one case. -/
namespace Talmud.NisanRentalMinimum
open Catalog

def paragraph3 : List String := ["ויש", "אומרים", "אף", "לשכירות", "בתים:", "תנו", "רבנן", "המשכיר", "בית", "לחבירו", "לשנה", "מונה", "שנים", "עשר", "חודש", "מיום", "ליום", "ואם", "אמר", "לשנה", "זו", "אפילו", "לא", "עמד", "אלא", "באחד", "באדר", "כיון", "שהגיע", "יום", "אחד", "בניסן", "עלתה", "לו", "שנה"]
def paragraph4 : List String := ["ואפילו", "למאן", "דאמר", "יום", "אחד", "בשנה", "חשוב", "שנה", "שאני", "הכא", "דלא", "טרח", "איניש", "למיגר", "ביתא", "לבציר", "מתלתין", "יומין"]

def words : List String := paragraph3 ++ paragraph4
def crosses (remaining : Nat) := 30 ≤ remaining

theorem textualCase (d : Nat) :
    ((words.drop 19).take 2 = ["לשנה", "זו"] ∧
     (words.drop 27).take 8 = ["כיון", "שהגיע", "יום", "אחד", "בניסן", "עלתה", "לו", "שנה"] ∧
     (words.drop 50).take 3 = ["לבציר", "מתלתין", "יומין"]) ∧
    ((1 ≤ d ∧ ¬ crosses d) ↔ 1 ≤ d ∧ d ≤ 29) := by
  refine ⟨by decide, ?_⟩
  unfold crosses
  omega

theorem consequence (d : Nat) :
    ((words.drop 21).take 6 = ["אפילו", "לא", "עמד", "אלא", "באחד", "באדר"] ∧
     (words.drop 50).take 3 = ["לבציר", "מתלתין", "יומין"]) ∧
    ((¬ crosses d ∧ crosses (d+1)) ↔ d = 29) := by
  refine ⟨by decide, ?_⟩
  unfold crosses
  omega

end Talmud.NisanRentalMinimum
