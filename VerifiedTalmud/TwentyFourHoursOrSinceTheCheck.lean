import VerifiedTalmud.Catalog
/-! 4b:7–8. The first input counts hours since the last clean check, here about seventy-two; the second is the twenty-four-hour window. The shorter period applies. Three hours have passed since her last check, which is shorter than a day, so she is impure from that check. -/
namespace Talmud.TwentyFourHoursOrSinceTheCheck
open Catalog

def paragraph7 : List String := ["מעת", "לעת", "ממעטת", "על", "יד", "מפקידה", "לפקידה", "כיצד", "בדקה", "עצמה", "באחד", "בשבת", "ומצאת", "טהורה", "וישבה", "שני", "ושלישי", "ולא", "בדקה", "ולרביעי", "בדקה", "ומצאה", "טמאה", "אין", "אומרים", "תטמא", "מפקידה", "לפקידה", "אלא", "מעת", "לעת"]
def paragraph8 : List String := ["ומפקידה", "לפקידה", "ממעטת", "על", "יד", "מעת", "לעת", "כיצד", "בדקה", "עצמה", "בשעה", "ראשונה", "ומצאת", "טהורה", "וישבה", "לה", "שניה", "ושלישית", "ולא", "בדקה", "ולרביעית", "בדקה", "ומצאה", "טמאה", "אין", "אומרים", "תטמא", "מעת", "לעת", "אלא", "מפקידה", "לפקידה"]

def words : List String := paragraph7 ++ paragraph8
abbrev retro (hoursSinceCheck window : Nat) : Nat := min hoursSinceCheck window

theorem textualCase  :
    ((words.drop 23).take 8 = ["אין", "אומרים", "תטמא", "מפקידה", "לפקידה", "אלא", "מעת", "לעת"]) ∧
    (retro 72 24 = 24) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 55).take 8 = ["אין", "אומרים", "תטמא", "מעת", "לעת", "אלא", "מפקידה", "לפקידה"]) ∧
    (retro 3 24 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwentyFourHoursOrSinceTheCheck
