import VerifiedTalmud.Catalog
/-! 37b:11–12. Abaye sets the case before the owner despaired. He holds that there is a commandment to redeem slaves as there is to redeem free people. -/
namespace Talmud.RansomedSlave
open Catalog

def paragraph11 : List String := ["אמר", "אביי", "לעולם", "לפני", "יאוש", "ולשום", "עבד", "ישתעבד", "לרבו", "ראשון", "לשום", "בן", "חורין", "לא", "ישתעבד", "לא", "לרבו", "ראשון", "ולא", "לרבו", "שני", "לרבו", "שני", "לא", "דהא", "לשום", "בן", "חורין", "פרקיה", "לרבו", "ראשון", "נמי", "לא", "דילמא", "ממנעי", "ולא", "פרקי"]
def paragraph12 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "בין", "כך", "ובין", "כך", "ישתעבד", "קסבר", "כשם", "שמצוה", "לפדות", "את", "בני", "חורין", "כך", "מצוה", "לפדות", "את", "העבדים"]

def words : List String := paragraph11 ++ paragraph12
abbrev serves (gamlielView ransomedAsSlave : Bool) := gamlielView || ransomedAsSlave

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 37).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 5 = ["ולשום", "עבד", "ישתעבד", "לרבו", "ראשון"]) ∧
    (serves false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 42).take 5 = ["בין", "כך", "ובין", "כך", "ישתעבד"]) ∧
    (serves true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RansomedSlave
