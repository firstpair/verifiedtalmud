import VerifiedTalmud.Catalog
/-! 42b:5–6. The first flag says the ox was never subject to death, the second that the owner slaughtered it first. A verse is needed only where the ox never became liable to death, as when it meant to kill an animal. The Gemara says that on Rabbi Akiva’s view too no verse is needed when the ox was liable from the start and was slaughtered first; Rabbi Eliezer’s answer is modeled, and Rabbi Akiva appears only as an abbreviation. -/
namespace Talmud.OxSlaughteredBeforeItsVerdict
open Catalog

def paragraph5 : List String := ["ורבי", "אליעזר", "נמי", "לישני", "ליה", "שקדם", "ושחטו", "אמר", "לך", "התם", "הוא", "דנתכוון", "להרוג", "את", "הבהמה", "והרג", "את", "האדם", "דשור", "לאו", "בר", "קטלא", "הוא", "כלל", "דס\"ד", "אמינא", "ניחייב", "אצטריך", "קרא", "למעוטי", "אבל", "הכא", "דמעיקרא", "בר", "קטלא", "הוה", "לא", "צריך", "קרא", "אע\"ג", "דשחטיה"]
def paragraph6 : List String := ["ולר\"ע", "נמי", "ודאי", "הכי", "הוה"]

def words : List String := paragraph5 ++ paragraph6
abbrev needsVerse (oxNeverLiable slaughteredFirst : Bool) : Bool := oxNeverLiable
abbrev answeredFor : Person := «rabbi-eliezer-b-hyrcanus»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 18).take 6 = ["דשור", "לאו", "בר", "קטלא", "הוא", "כלל"]) ∧
    (needsVerse true s = true ∧ needsVerse false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 42).take 4 = ["נמי", "ודאי", "הכי", "הוה"]) ∧
    (answeredFor = «rabbi-eliezer-b-hyrcanus» ∧ needsVerse false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxSlaughteredBeforeItsVerdict
