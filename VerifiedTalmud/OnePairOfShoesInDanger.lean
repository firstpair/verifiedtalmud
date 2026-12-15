import VerifiedTalmud.Catalog
/-! 95b:4–5. The input is Rabbi Meir’s view and how many pairs he can wear. The mishna lets him carry them in pairs, one pair at a time, not more. Rabbi Meir lets one wear all that one can wear, so the anonymous mishna is not his. -/
namespace Talmud.OnePairOfShoesInDanger
open Catalog

def paragraph4 : List String := ["גמ׳", "זוג", "אחד", "אין", "טפי", "לא", "לימא", "תנן", "סתמא", "דלא", "כרבי", "מאיר"]
def paragraph5 : List String := ["דאי", "כרבי", "מאיר", "האמר", "לובש", "כל", "מה", "שיכול", "ללבוש", "ועוטף", "כל", "מה", "שיכול", "לעטוף", "דתנן", "ולשם", "מוציא", "כל", "כלי", "תשמישו", "ולובש", "כל", "מה", "שיכול", "ללבוש", "ועוטף", "כל", "מה", "שיכול", "לעטוף"]

def words : List String := paragraph4 ++ paragraph5
abbrev pairsTaken (meirView : Bool) (canWear : Nat) : Nat := if meirView then canWear else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 2 = ["כרבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 5 = ["זוג", "אחד", "אין", "טפי", "לא"]) ∧
    (pairsTaken false 3 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 5 = ["לובש", "כל", "מה", "שיכול", "ללבוש"]) ∧
    (pairsTaken true 3 = 3 ∧ pairsTaken false 3 < pairsTaken true 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnePairOfShoesInDanger
