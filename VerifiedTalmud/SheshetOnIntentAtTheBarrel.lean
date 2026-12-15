import VerifiedTalmud.Catalog
/-! 146a:8–9. He treats the act as making an opening. The pair identifies the respondent and the authority quoted in the challenge. The second act is read as a display of generosity. In this pair of cases the attributed intention changes the result. -/
namespace Talmud.SheshetOnIntentAtTheBarrel
open Catalog

def paragraph8 : List String := ["בעו", "מיניה", "מרב", "ששת", "מהו", "למיברז", "חביתא", "בבורטיא", "בשבתא", "לפיתחא", "קמיכוין", "ואסיר", "או", "דילמא", "לעין", "יפה", "קמיכוין", "ושרי", "א\"ל", "לפיתחא", "קא", "מכוין", "ואסיר"]
def paragraph9 : List String := ["מיתיבי", "רשב\"ג", "אומר", "מביא", "אדם", "חבית", "של", "יין", "ומתיז", "ראשה", "בסייף", "התם", "ודאי", "לעין", "יפה", "קמיכוין", "הכא", "אם", "איתא", "דלעין", "יפה", "קמיכוין", "לפתוחי", "מיפתח:"]

def words : List String := paragraph8 ++ paragraph9
abbrev permitted (intendedOpening : Bool) := !intendedOpening
abbrev readings : Person × Person := («rav-sheshet»,«rabban-shimon-b-gamliel-(ii)»)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 2 = ["מרב", "ששת"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 24).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 4 = ["לפיתחא", "קא", "מכוין", "ואסיר"]) ∧
    (readings.1 = «rav-sheshet» ∧ permitted true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 23).take 3 = ["מיתיבי", "רשב\"ג", "אומר"] ∧
     (words.drop 34).take 5 = ["התם", "ודאי", "לעין", "יפה", "קמיכוין"]) ∧
    (readings.2 = «rabban-shimon-b-gamliel-(ii)» ∧ permitted false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheshetOnIntentAtTheBarrel
