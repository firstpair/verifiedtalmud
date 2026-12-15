import VerifiedTalmud.Catalog
/-! 93b:1–2. The first flag marks blood received in a vessel, the second enough for sprinkling. Blood spilled on the floor and gathered does not require it. The flags are as before. It excludes blood received in two vessels, each with less than enough for sprinkling. -/
namespace Talmud.LessThanSprinklingInTwoVessels
open Catalog

def paragraph1 : List String := ["הא", "תו", "ל\"ל", "מה", "טעם", "קאמר", "מה", "טעם", "נשפך", "על", "הרצפה", "ואספו", "אין", "טעון", "כיבוס", "לפי", "שאין", "טעון", "כיבוס", "אלא", "דם", "שנתקבל", "בכלי", "וראוי", "להזייה:"]
def paragraph2 : List String := ["ראוי", "להזאה:", "למעוטי", "מאי", "למעוטי", "קיבל", "פחות", "מכדי", "הזייה", "בכלי", "זה", "ופחות", "מכדי", "הזייה", "בכלי", "זה"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsLaundering (inVessel fitAmount : Bool) : Bool := inVessel && fitAmount

theorem textualCase (f : Bool) :
    ((words.drop 21).take 3 = ["שנתקבל", "בכלי", "וראוי"]) ∧
    (needsLaundering false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 30).take 6 = ["קיבל", "פחות", "מכדי", "הזייה", "בכלי", "זה"]) ∧
    (needsLaundering true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LessThanSprinklingInTwoVessels
