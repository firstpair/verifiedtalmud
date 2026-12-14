import VerifiedTalmud.Catalog
/-! 97b:4–5. Six cubits of five handbreadths and four of six. Half of fifty-four is twenty-seven; the stretch from corners to ledge is twenty-four. -/
namespace Talmud.AltarHeightInHandbreadths
open Catalog

def paragraph4 : List String := ["גובה", "המזבח", "כמה", "הוי", "עשר", "אמות", "שית", "בני", "חמשה", "חמשה", "וארבעי", "בני", "שיתא", "שיתא"]
def paragraph5 : List String := ["מזבח", "כמה", "הוי", "חמשין", "וארבעה", "פלגיה", "דמזבח", "כמה", "הוי", "עשרים", "ושבעה", "מקרנות", "ועד", "סובב", "כמה", "הוי", "עשרים", "וארבעה", "כמה", "בציר", "לפלגיה", "דמזבח", "תלתא", "ותנן", "חוט", "של", "סקרא", "חוגרו", "באמצע", "כדי", "להבדיל", "בין", "דמים", "העליונים", "לדמים", "התחתונים"]

def words : List String := paragraph4 ++ paragraph5


theorem textualCase (short long : Nat) :
    ((words.drop 6).take 8 = ["שית", "בני", "חמשה", "חמשה", "וארבעי", "בני", "שיתא", "שיתא"]) ∧
    (short = 6 → long = 4 → short * 5 + long * 6 = 54) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (height upper : Nat) :
    ((words.drop 32).take 5 = ["כמה", "בציר", "לפלגיה", "דמזבח", "תלתא"]) ∧
    (height = 54 → upper = 24 → height / 2 - upper = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AltarHeightInHandbreadths
