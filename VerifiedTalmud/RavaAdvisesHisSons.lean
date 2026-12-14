import VerifiedTalmud.Catalog
/-! 8b:8–9. One reason is danger; the other is spoiling the meal. The first flag marks passing behind the synagogue; the second marks the time when the congregation prays. -/
namespace Talmud.RavaAdvisesHisSons
open Catalog

def paragraph8 : List String := ["אמר", "להו", "רבא", "לבניה", "כשאתם", "חותכין", "בשר", "אל", "תחתכו", "על", "גב", "היד", "איכא", "דאמרי", "משום", "סכנה", "ואיכא", "דאמרי", "משום", "קלקול", "סעודה"]
def paragraph9 : List String := ["ואל", "תשבו", "על", "מטת", "ארמית", "ואל", "תעברו", "אחורי", "בית", "הכנסת", "בשעה", "שהצבור", "מתפללין.", "ואל", "תשבו", "על", "מטת", "ארמית.", "איכא", "דאמרי", "לא", "תגנו", "בלא", "ק\"ש", "ואיכא", "דאמרי", "דלא", "תנסבו", "גיורתא", "וא\"ד", "ארמית", "ממש"]

def words : List String := paragraph8 ++ paragraph9
abbrev forbiddenPass (behindSynagogue praying : Bool) : Bool := behindSynagogue && praying

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (d s : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 9 = ["איכא", "דאמרי", "משום", "סכנה", "ואיכא", "דאמרי", "משום", "קלקול", "סעודה"]) ∧
    (d = 1 → s = 1 → d + s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 26).take 7 = ["ואל", "תעברו", "אחורי", "בית", "הכנסת", "בשעה", "שהצבור"]) ∧
    (forbiddenPass true p = p ∧ forbiddenPass false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavaAdvisesHisSons
