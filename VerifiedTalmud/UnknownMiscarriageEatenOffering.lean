import VerifiedTalmud.Catalog
/-! 28a:7–8. She keeps the stringencies of both a male and a female birth; the model counts the days of impurity of Leviticus 12, seven for a male and fourteen for a female, so the stricter count applies. Rav Yosef asks why she is not also treated as a menstruant. The first flag marks a doubtful birth, the second that the mishna had also called her a menstruant. Abaye answers that such wording would suggest her offering is brought but not eaten; the mishna teaches that it is eaten. -/
namespace Talmud.UnknownMiscarriageEatenOffering
open Catalog

def paragraph7 : List String := ["מתיב", "רב", "יוסף", "המפלת", "ואין", "ידוע", "מה", "הפילה", "תשב", "לזכר", "ולנקבה", "ואי", "ס\"ד", "כל", "כהאי", "גוונא", "אימא", "הרחיקה", "לידתה", "לתני", "ולנדה"]
def paragraph8 : List String := ["אמר", "אביי", "אי", "תנא", "לנדה", "הוה", "אמינא", "מביאה", "קרבן", "ואינו", "נאכל", "קמ\"ל", "דנאכל"]

def words : List String := paragraph7 ++ paragraph8
abbrev impureDays (male female : Bool) : Nat := if female then 14 else if male then 7 else 0
abbrev eaten (doubtfulBirth taughtNiddah : Bool) : Bool := !doubtfulBirth || !taughtNiddah

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 21).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 4 = ["תשב", "לזכר", "ולנקבה", "ואי"]) ∧
    (impureDays true true = 14 ∧ impureDays true false = 7 ∧ impureDays false true = 14) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 26).take 6 = ["הוה", "אמינא", "מביאה", "קרבן", "ואינו", "נאכל"]) ∧
    (eaten true false = true ∧ eaten true true = false ∧ eaten false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.UnknownMiscarriageEatenOffering
