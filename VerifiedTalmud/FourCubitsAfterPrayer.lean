import VerifiedTalmud.Catalog
/-! 27b:14–17. The first flag marks one who urinated and then prays, the second one who prayed and then urinates. The case of one who urinated is already taught in the mishna about excrement. For the whole of those four cubits his prayer is still arranged in his mouth and his lips still move. -/
namespace Talmud.FourCubitsAfterPrayer
open Catalog

def paragraph14 : List String := ["תני", "תנא", "קמיה", "דרב", "נחמן", "המתפלל", "מרחיק", "ד\"א", "ומשתין", "והמשתין", "מרחיק", "ד\"א", "ומתפלל"]
def paragraph15 : List String := ["א\"ל", "בשלמא", "המשתין", "מרחיק", "ד\"א", "ומתפלל", "תנינא", "כמה", "ירחיק", "מהן", "ומן", "הצואה", "ד\"א"]
def paragraph16 : List String := ["אלא", "המתפלל", "מרחיק", "ד\"א", "ומשתין", "למה", "לי", "אי", "הכי", "קדשתינהו", "לכולהו", "שבילי", "דנהרדעא", "תני"]
def paragraph17 : List String := ["ישהה", "בשלמא", "משתין", "ישהה", "כדי", "הילוך", "ד\"א", "משום", "ניצוצות", "אלא", "מתפלל", "ישהה", "כדי", "הילוך", "ד\"א", "ל\"ל", "אמר", "רב", "אשי", "שכל", "ד\"א", "תפלתו", "סדורה", "בפיו", "ורחושי", "מרחשן", "שפוותיה:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev waitCubits (urinatedFirst prayedFirst : Bool) : Nat := if urinatedFirst || prayedFirst then 4 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 3 = ["קמיה", "דרב", "נחמן"]) else
  if p = «rav-ashi» then decide ((words.drop 56).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 3 = ["בשלמא", "המשתין", "מרחיק"]) ∧
    (waitCubits true p = 4 ∧ waitCubits false false = 0) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 61).take 5 = ["תפלתו", "סדורה", "בפיו", "ורחושי", "מרחשן"]) ∧
    (waitCubits u true = 4) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.FourCubitsAfterPrayer
