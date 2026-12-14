import VerifiedTalmud.Catalog
/-! 58b:12–13. Only if she killed it; on his view (second flag) the result follows the killing. The baraita’s רשב"ג is taken as Rabban Shimon ben Gamliel of Usha. On their view she may attribute it whether or not she killed a louse, which has no end of leniency. -/
namespace Talmud.LouseKilledOrNotKilled
open Catalog

def paragraph12 : List String := ["הרגה", "מאכולת:", "הרגה", "אין", "לא", "הרגה", "לא", "מתני'", "מני", "רשב\"ג", "היא", "דתניא", "הרגה", "תולה", "לא", "הרגה", "אינה", "תולה", "דברי", "רשב\"ג", "וחכ\"א", "בין", "כך", "ובין", "כך", "תולה"]
def paragraph13 : List String := ["אמר", "רשב\"ג", "לדברי", "אין", "קץ", "ולדברי", "חברי", "אין", "סוף"]

def words : List String := paragraph12 ++ paragraph13
abbrev attributes (killedLouse shimonView : Bool) := killedLouse || !shimonView

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 26).take 3 = ["אמר", "רשב\"ג", "לדברי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 12).take 6 = ["הרגה", "תולה", "לא", "הרגה", "אינה", "תולה"]) ∧
    (attributes k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 28).take 7 = ["לדברי", "אין", "קץ", "ולדברי", "חברי", "אין", "סוף"]) ∧
    (attributes k false = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.LouseKilledOrNotKilled
