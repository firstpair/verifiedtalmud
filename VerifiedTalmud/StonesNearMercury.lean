import VerifiedTalmud.Catalog
/-! 50a:1–2. The flag says whether within its four cubits. Its four cubits. -/
namespace Talmud.StonesNearMercury
open Catalog

def paragraph1 : List String := ["במקורבות", "נמי", "דאיכא", "למימר", "מיניה", "נפל", "ד\"ה", "אסורות", "כי", "פליגי", "במרוחקות"]
def paragraph2 : List String := ["והא", "בצד", "מרקוליס", "קתני", "מאי", "בצד", "בצד", "ארבע", "אמות", "דידיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden3311 (withinFour : Bool) : Bool := withinFour

theorem textualCase  :
    ((words.drop 0).take 8 = ["במקורבות", "נמי", "דאיכא", "למימר", "מיניה", "נפל", "ד\"ה", "אסורות"]) ∧
    (forbidden3311 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["מאי", "בצד", "בצד", "ארבע", "אמות", "דידיה"]) ∧
    (forbidden3311 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StonesNearMercury
