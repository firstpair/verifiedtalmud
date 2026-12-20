import VerifiedTalmud.Catalog
/-! 80b:14. Rav Yehuda reports Rav’s distinction by conduct. In a test model of the proposed support, requiring a particular skill in the escort case can yield a stricter selection even among upright men. The next page completes the reason. With a pair taken to know the warning and a pair lacking that skill, both a general conduct requirement and a policy based on warning alone make the same escort selection for upright men. -/
namespace Talmud.AnEscortAbleToWarn
open Catalog

def words : List String := ["נימא", "מסייע", "ליה", "מוסרין", "לו", "שני", "תלמידי", "חכמים", "שמא", "יבא", "עליה", "בדרך", "תלמידי", "חכמים", "אין", "אינשי", "דעלמא", "לא", "שאני", "תלמידי", "חכמים", "דידעי"]
def context80bp13 : List String := ["אבל", "אשה", "אחת", "אמר", "רב", "יהודה", "אמר", "רב", "לא", "שנו", "אלא", "בכשרים", "אבל", "בפרוצים", "אפילו", "בי", "עשרה", "נמי", "לא", "הוה", "מעשה", "והוציאוה", "עשרה", "במטה", "אמר", "רב", "יוסף", "תדע", "דמיחברי", "בי", "עשרה", "וגנבי", "כשורא", "ולא", "מיכספי", "מהדדי"]
def context81ap1 : List String := ["לאתרויי", "ביה"]


def ordinary (upright : Bool) := upright
def escort (upright canWarn : Bool) := upright && canWarn

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context80bp13.drop 3).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context80bp13.drop 6).take 4 = ["אמר", "רב", "לא", "שנו"]) else
  false

theorem test (u s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (context80bp13.drop 10).take 9 = ["אלא", "בכשרים", "אבל", "בפרוצים", "אפילו", "בי", "עשרה", "נמי", "לא"] ∧
     (words.drop 3).take 5 = ["מוסרין", "לו", "שני", "תלמידי", "חכמים"] ∧
     (words.drop 12).take 6 = ["תלמידי", "חכמים", "אין", "אינשי", "דעלמא", "לא"]) ∧
    (ordinary u ≠ escort u s ↔ u = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases s <;> decide

theorem skill (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (context81ap1.drop 0).take 2 = ["לאתרויי", "ביה"] ∧
     (words.drop 18).take 4 = ["שאני", "תלמידי", "חכמים", "דידעי"]) ∧
    (escort true s = s ∧ (ordinary true ≠ escort true s ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AnEscortAbleToWarn
