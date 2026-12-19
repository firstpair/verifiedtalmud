import VerifiedTalmud.Catalog
/-! 19a:1–2. Shoemakers’ black. Ashurit. -/
namespace Talmud.AshuritScript
open Catalog

def paragraph1 : List String := ["קנקנתום", "חרתא", "דאושכפי", "דיפתרא", "דמליח", "וקמיח", "ולא", "עפיץ", "נייר", "מחקא:"]
def paragraph2 : List String := ["עד", "שתהא", "כתובה", "אשורית:", "דכתיב", "ככתבם", "וכזמנם:"]

def words : List String := paragraph1 ++ paragraph2
abbrev script3607 : String := "Ashurit"

theorem textualCase  :
    ((words.drop 0).take 3 = ["קנקנתום", "חרתא", "דאושכפי"]) ∧
    (script3607 = "Ashurit") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["עד", "שתהא", "כתובה", "אשורית:"]) ∧
    (script3607 = "Ashurit") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshuritScript
