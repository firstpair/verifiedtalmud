import VerifiedTalmud.Catalog
/-! 103a:8–11. The heirs must support and house her there. When no qualifying objection is raised, the Mishnah allows them to condition maintenance on residence. Accept the specific objection about their youth. Maintenance continues there, while continued use of household articles as before is tied to her husband’s home. -/
namespace Talmud.WidowChoosingResidence
open Catalog

def paragraph8 : List String := ["מתני׳", "אלמנה", "שאמרה", "אי", "אפשי", "לזוז", "מבית", "בעלי", "אין", "היורשין", "יכולין", "לומר", "לה", "לכי", "לבית", "אביך", "ואנו", "זנין", "אותך", "אלא", "זנין", "אותה", "ונותנין", "לה", "מדור", "לפי", "כבודה"]
def paragraph9 : List String := ["אמרה", "אי", "אפשי", "לזוז", "מבית", "אבא", "יכולין", "היורשין", "לומר", "לה", "אם", "את", "אצלנו", "יש", "ליך", "מזונות", "ואם", "אין", "את", "אצלנו", "אין", "ליך", "מזונות"]
def paragraph10 : List String := ["אם", "היתה", "טוענת", "מפני", "שהיא", "ילדה", "והן", "ילדים", "זנין", "אותה", "והיא", "בבית", "אביה:"]
def paragraph11 : List String := ["גמ׳", "תנו", "רבנן", "משתמשת", "במדור", "כדרך", "שמשתמשת", "בחיי", "בעלה", "בעבדים", "ושפחות", "כדרך", "שמשתמשת", "בחיי", "בעלה", "בכרים", "וכסתות", "כדרך", "שמשתמשת", "בחיי", "בעלה", "בכלי", "כסף", "ובכלי", "זהב", "כדרך", "שמשתמשת", "בחיי", "בעלה", "שכך", "כתב", "לה", "ואת", "תהא", "יתבת", "בביתי", "ומיתזנא", "מנכסי", "כל", "ימי", "מגר", "ארמלותיך", "בביתי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def mustMaintain (atHusbandHome youthObjection : Bool) :=
  atHusbandHome || youthObjection
def continuesUse (atHusbandHome priorUse : Bool) :=
  atHusbandHome && priorUse

theorem textualCase (home : Bool) :
    ((words.drop 3).take 5 = ["אי", "אפשי", "לזוז", "מבית", "בעלי"] ∧
     (words.drop 22).take 5 = ["ונותנין", "לה", "מדור", "לפי", "כבודה"] ∧
     (words.drop 37).take 6 = ["אם", "את", "אצלנו", "יש", "ליך", "מזונות"]) ∧
    (mustMaintain home false = true ↔ home = true) := by
  refine ⟨by decide, ?_⟩
  cases home <;> decide

theorem consequence (prior : Bool) :
    ((words.drop 53).take 10 = ["מפני", "שהיא", "ילדה", "והן", "ילדים", "זנין", "אותה", "והיא", "בבית", "אביה:"] ∧
     (words.drop 68).take 4 = ["כדרך", "שמשתמשת", "בחיי", "בעלה"]) ∧
    (mustMaintain false true = true ∧ continuesUse false prior = false ∧ continuesUse true prior = prior) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> decide

end Talmud.WidowChoosingResidence
