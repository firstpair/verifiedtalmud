import VerifiedTalmud.Catalog
/-! 26b:2–3. The first flag marks Rabban Shimon ben Gamliel’s view, the second concern for contempt of the court. The first tanna fears contempt once he was downgraded; Rabban Shimon ben Gamliel says we downgraded and we restore, without that concern. רשב"ג is taken to be rabban-shimon-b-gamliel-(ii). The first flag marks that the dispute concerns contempt of the court, the second witnesses who come two against two. If so, they would dispute even with two and two, not only when the witnesses came one by one. -/
namespace Talmud.ContemptForTheCourtAndTwoAgainstTwo
open Catalog

def paragraph2 : List String := ["והכא", "במיחש", "לזילותא", "דבי", "דינא", "קמיפלגי", "תנא", "קמא", "סבר", "כיון", "דאחתיניה", "לא", "מסקינן", "ליה", "חיישינן", "לזילותא", "דבי", "דינא", "ורשב\"ג", "סבר", "אנן", "אחתינן", "ליה", "ואנן", "מסקינן", "ליה", "ולזילותא", "דבי", "דינא", "לא", "חיישינן"]
def paragraph3 : List String := ["מתקיף", "לה", "רב", "אשי", "אי", "הכי", "אפי'", "תרי", "ותרי", "נמי"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayRestore (rsbg concernContempt : Bool) : Bool := rsbg || !concernContempt
abbrev objection (aboutContempt twoAndTwo : Bool) : Bool := aboutContempt && twoAndTwo

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 18).take 1 = ["ורשב\"ג"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 20).take 6 = ["אנן", "אחתינן", "ליה", "ואנן", "מסקינן", "ליה"]) ∧
    (mayRestore true c = true ∧ mayRestore false true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 31).take 4 = ["מתקיף", "לה", "רב", "אשי"]) ∧
    (objection true t = t ∧ objection false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ContemptForTheCourtAndTwoAgainstTwo
