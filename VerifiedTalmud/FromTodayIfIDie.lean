import VerifiedTalmud.Catalog
/-! 72a:6–7. Rav Kahana reports it in the name of Rav. The other inference excludes the view that Rabbi Yose concedes in a certain case. A true flag marks wording that takes effect from now. -/
namespace Talmud.FromTodayIfIDie
open Catalog

def paragraph6 : List String := ["ישמעו", "לאפוקי", "ממ\"ד", "מודה", "רבי", "יוסי", "באומר", "אמרו", "קולו", "לאפוקי", "מדרב", "כהנא", "אמר", "רב:"]
def paragraph7 : List String := ["מתני׳", "זה", "גיטיך", "אם", "מתי", "זה", "גיטיך", "מחולי", "זה", "זה", "גיטיך", "לאחר", "מיתה", "לא", "אמר", "כלום", "מהיום", "אם", "מתי", "מעכשיו", "אם", "מתי", "ה\"ז", "גט"]

def words : List String := paragraph6 ++ paragraph7
abbrev reportedFrom (p : Person) : Bool := decide (p = «rav»)
abbrev valid (fromNow : Bool) := fromNow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 1 = ["יוסי"]) else
  if p = «rav» then decide ((words.drop 12).take 2 = ["אמר", "רב:"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 6 = ["קולו", "לאפוקי", "מדרב", "כהנא", "אמר", "רב:"]) ∧
    (reportedFrom «rav» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 5 = ["לאחר", "מיתה", "לא", "אמר", "כלום"] ∧
     (words.drop 33).take 5 = ["מעכשיו", "אם", "מתי", "ה\"ז", "גט"]) ∧
    (valid f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FromTodayIfIDie
