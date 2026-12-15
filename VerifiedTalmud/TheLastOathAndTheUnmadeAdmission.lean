import VerifiedTalmud.Catalog
/-! 106b:1–2. Track the two routes to payment in the objection. WitnessesBind means the claim remains enforceable by evidence. Under the challenged alternative no testimony can impose payment. A possible future admission does not count as one already made. -/
namespace Talmud.TheLastOathAndTheUnmadeAdmission
open Catalog

def paragraph1 : List String := ["אי", "אמרת", "בשלמא", "נשבע", "כי", "אתו", "עדים", "מיחייב", "אמטו", "להכי", "מחייבינן", "ליה", "קרבן", "אשבועה", "בתרייתא", "הואיל", "ויכול", "לחזור", "ולהודות"]
def paragraph2 : List String := ["אלא", "אי", "אמרת", "כי", "אתו", "עדים", "פטור", "מי", "איכא", "מידי", "דאילו", "אתי", "סהדי", "ומסהדי", "ביה", "פטור", "ואנן", "ניקו", "ניחייביה", "קרבן", "אשבועה", "הואיל", "ויכול", "לחזור", "ולהודות", "השתא", "מיהת", "לא", "אודי:"]

def words : List String := paragraph1 ++ paragraph2
abbrev liveClaim (witnessesBind admitted : Bool) := witnessesBind || admitted

theorem textualCase (a : Bool) :
    ((words.drop 4).take 4 = ["כי", "אתו", "עדים", "מיחייב"] ∧
     (words.drop 15).take 4 = ["הואיל", "ויכול", "לחזור", "ולהודות"]) ∧
    (liveClaim true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 22).take 4 = ["כי", "אתו", "עדים", "פטור"] ∧
     (words.drop 44).take 4 = ["השתא", "מיהת", "לא", "אודי:"]) ∧
    (liveClaim false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheLastOathAndTheUnmadeAdmission
