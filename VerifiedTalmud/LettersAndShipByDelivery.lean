import VerifiedTalmud.Catalog
/-! 76a:6–7. Both a written bill and delivery of the note. The flags mark each. By Rabbi Yehuda HaNasi it is; the Sages disagree. The first flag marks passing, the second Rabbi’s view. -/
namespace Talmud.LettersAndShipByDelivery
open Catalog

def paragraph6 : List String := ["ובפלוגתא", "דהני", "תנאי", "דתניא", "אותיות", "נקנות", "במסירה", "דברי", "רבי", "וחכמים", "אומרים", "בין", "כתב", "ולא", "מסר", "בין", "מסר", "ולא", "כתב", "לא", "קנה", "עד", "שיכתוב", "וימסור"]
def paragraph7 : List String := ["במאי", "אוקימתא", "כרבי", "ספינה", "נמי", "תיקני", "במסירה", "דתניא", "ספינה", "נקנית", "במסירה", "דברי", "רבי", "וחכמים", "אומרים", "לא", "קנה"]

def words : List String := paragraph6 ++ paragraph7
abbrev sagesAcquire (wrote delivered : Bool) := wrote && delivered
abbrev shipAcquired (byDelivery rebbiView : Bool) := byDelivery && rebbiView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 6).take 3 = ["במסירה", "דברי", "רבי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 19).take 5 = ["לא", "קנה", "עד", "שיכתוב", "וימסור"]) ∧
    (sagesAcquire true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 32).take 5 = ["ספינה", "נקנית", "במסירה", "דברי", "רבי"]) ∧
    (shipAcquired true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LettersAndShipByDelivery
