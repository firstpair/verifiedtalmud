import VerifiedTalmud.Catalog
/-! 10b:14–15. The flags mark Rabbi’s view, fledglings rather than pouches, and that they were tied together. Fledglings hop apart even when tied; pouches tied together do not come apart, so finding them is presumed to be finding the same ones. The flags are as before. Rabbi holds that pouches too are sometimes separated, so he never presumes they are the same. Plain Rabbi is Rabbi Yehuda HaNasi. -/
namespace Talmud.TiedFledglingsAndTiedPouches
open Catalog

def paragraph14 : List String := ["אמר", "רב", "אשי", "הכא", "בגוזלות", "מקושרים", "וכיסים", "מקושרים", "עסקינן", "גוזלות", "מנתחי", "אהדדי", "כיסין", "לא", "מנתחי", "אהדדי"]
def paragraph15 : List String := ["ורבי", "אמר", "לך", "כיסין", "נמי", "זמנין"]

def words : List String := paragraph14 ++ paragraph15
abbrev presumedSame (rabbiView fledglings tied : Bool) : Bool := tied && !fledglings && !rabbiView

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rabi» then decide ((words.drop 16).take 1 = ["ורבי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 9).take 7 = ["גוזלות", "מנתחי", "אהדדי", "כיסין", "לא", "מנתחי", "אהדדי"]) ∧
    (presumedSame false true t = false ∧ presumedSame false false true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f t : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 6 = ["ורבי", "אמר", "לך", "כיסין", "נמי", "זמנין"]) ∧
    (presumedSame true f t = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

end Talmud.TiedFledglingsAndTiedPouches
