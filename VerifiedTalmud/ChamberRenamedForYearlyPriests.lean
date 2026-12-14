import VerifiedTalmud.Catalog
/-! 8b:6–7. The first flag marks priests who paid money for the High Priesthood, the second that they were replaced every twelve months like the parhedrin officials. In the early era neither held. Balvatei here names the chamber (councillors), not a person. Once the office was bought and changed yearly, the chamber took the name of the yearly officials. -/
namespace Talmud.ChamberRenamedForYearlyPriests
open Catalog

def paragraph6 : List String := ["ללשכת", "פרהדרין", "וכו'", "תניא", "רבי", "יהודה", "וכי", "לשכת", "פרהדרין", "היתה", "והלא", "לשכת", "בלווטי", "היתה"]
def paragraph7 : List String := ["אלא", "בתחלה", "היו", "קורין", "אותה", "לשכת", "בלווטי", "ומתוך", "שנותנין", "עליו", "ממון", "לכהונה", "ומחליפין", "אותה", "כל", "שנים", "עשר", "חודש", "כפרהדרין", "הללו", "שמחליפין", "אותם", "כל", "שנים", "עשר", "חודש", "לפיכך", "היו", "קוראין", "אותה", "לשכת", "פרהדרין"]

def words : List String := paragraph6 ++ paragraph7
abbrev calledParhedrin (paidForOffice replacedYearly : Bool) : Bool := paidForOffice && replacedYearly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 4 = ["והלא", "לשכת", "בלווטי", "היתה"]) ∧
    (calledParhedrin false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 6 = ["ומחליפין", "אותה", "כל", "שנים", "עשר", "חודש"]) ∧
    (calledParhedrin true true = true ∧ calledParhedrin true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChamberRenamedForYearlyPriests
