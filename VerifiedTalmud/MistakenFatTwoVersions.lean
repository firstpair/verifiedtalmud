import VerifiedTalmud.Catalog
/-! 2a:13–14. The flags record acting in reliance on the court and mistaking forbidden fat for permitted fat after the court ruled. The Gemara answers this reading with a doubt. The same flags under the other version of Rava’s proof, before its rejection. -/
namespace Talmud.MistakenFatTwoVersions
open Catalog

def paragraph13 : List String := ["אמר", "רבא", "תא", "שמע", "הלך", "יחיד", "ועשה", "שוגג", "על", "פיהם", "כו'", "שוגג", "על", "פיהם", "למה", "לי", "לאו", "לאתויי", "הורו", "ב\"ד", "שחלב", "מותר", "ונתחלף", "לו", "חלב", "בשומן", "ואכלו", "פטור", "דלמא", "שוגג", "על", "פיהם", "הוא", "דפטור", "אבל", "נתחלף", "לו", "חלב", "בשומן", "ואכלו", "חייב"]
def paragraph14 : List String := ["איכא", "דאמרי", "אמר", "רבא", "ת\"ש", "הלך", "יחיד", "ועשה", "שוגג", "על", "פיהם", "מאי", "לאו", "שוגג", "על", "פיהם", "הוא", "דפטור", "אבל", "נתחלף", "לו", "חלב", "בשומן", "ואכלו", "חייב", "דלמא", "או", "שוגג", "או", "על", "פיהם"]

def words : List String := paragraph13 ++ paragraph14
abbrev exemptV1 (relied swapped : Bool) := relied || swapped
abbrev exemptV2 (relied _swapped : Bool) := relied

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 6 = ["ונתחלף", "לו", "חלב", "בשומן", "ואכלו", "פטור"]) ∧
    (exemptV1 false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 52).take 7 = ["מאי", "לאו", "שוגג", "על", "פיהם", "הוא", "דפטור"] ∧
     (words.drop 34).take 7 = ["אבל", "נתחלף", "לו", "חלב", "בשומן", "ואכלו", "חייב"]) ∧
    (exemptV2 false s = false ∧ exemptV1 false true ≠ exemptV2 false true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MistakenFatTwoVersions
