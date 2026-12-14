import VerifiedTalmud.Catalog
/-! 98a:2–3. Heights in handbreadths: the altar is fifty-eight, so half of it is twenty-nine. From the horns to the ledge is twenty-three handbreadths, so the ledge stands six above the middle. -/
namespace Talmud.HalfTheAltarInHandbreadths
open Catalog

def paragraph2 : List String := ["מזבח", "כמה", "הוי", "חמשין", "ותמניא", "פלגיה", "דמזבח", "כמה", "הוי", "עשרין", "ותשעה", "מקרנות", "ועד", "סובב", "כמה", "הוו", "עשרין", "ותלתא"]
def paragraph3 : List String := ["כמה", "בציר", "לפלגיה", "דמזבח", "שיתא", "ותנן", "אם", "עשאה", "למטה", "מרגליו", "אפילו", "אמה", "אחת", "כשירה"]

def words : List String := paragraph2 ++ paragraph3
abbrev half (h : Nat) := h / 2

theorem textualCase (h : Nat) :
    ((words.drop 5).take 6 = ["פלגיה", "דמזבח", "כמה", "הוי", "עשרין", "ותשעה"]) ∧
    (h = 58 → half h = 29) := by
  refine ⟨by decide, ?_⟩
  unfold half
  omega

theorem consequence (h c : Nat) :
    ((words.drop 18).take 5 = ["כמה", "בציר", "לפלגיה", "דמזבח", "שיתא"]) ∧
    (h = 58 → c = 23 → half h - c = 6) := by
  refine ⟨by decide, ?_⟩
  unfold half
  omega

end Talmud.HalfTheAltarInHandbreadths
