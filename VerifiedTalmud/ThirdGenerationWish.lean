import VerifiedTalmud.Catalog
/-! 78b:10. Take ten from the question and three from Rabbi Eliezer’s reply. The flag marks a line of that status. The statement is recorded as given, without the qualifications discussed later in the passage. -/
namespace Talmud.ThirdGenerationWish
open Catalog

def words : List String := ["שאלו", "את", "רבי", "אליעזר", "ממזרת", "לאחר", "עשרה", "דרי", "מהו", "אמר", "להם", "מי", "יתן", "לי", "דור", "שלישי", "ואטהרנו", "אלמא", "קסבר", "ממזרא", "לא", "חיי", "וכן", "אמר", "רב", "הונא", "ממזרא", "לא", "חיי"]

abbrev survives (mamzer : Bool) := !mamzer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 1 = ["אליעזר"]) else
  if p = «rav-huna» then decide ((words.drop 25).take 1 = ["הונא"]) else
  false

theorem textualCase (q w : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 4).take 5 = ["ממזרת", "לאחר", "עשרה", "דרי", "מהו"] ∧
     (words.drop 11).take 6 = ["מי", "יתן", "לי", "דור", "שלישי", "ואטהרנו"]) ∧
    (q = 10 → w = 3 → w < q ∧ q - w = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 22).take 7 = ["וכן", "אמר", "רב", "הונא", "ממזרא", "לא", "חיי"]) ∧
    (survives m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ThirdGenerationWish
