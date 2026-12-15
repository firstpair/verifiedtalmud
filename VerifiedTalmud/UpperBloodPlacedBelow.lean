import VerifiedTalmud.Catalog
/-! 52b:7–8. The corners of the altar cleanse the upper placements, so one might argue that if placed below they are valid. “It” teaches that the sin offering whose blood belongs above does not atone if placed below. -/
namespace Talmud.UpperBloodPlacedBelow
open Catalog

def paragraph7 : List String := ["לא", "אם", "אמרת", "בדמים", "הפנימיים", "שאין", "מזבח", "הפנימי", "ממרקן", "תאמר", "בעליונים", "שהרי", "קרנות", "ממרקות", "אותן", "אם", "נתנן", "למטה", "כשרים"]
def paragraph8 : List String := ["ת\"ל", "אותה", "אותה", "שניתן", "דמים", "למעלה", "ולא", "שניתן", "דמה", "למטה"]

def words : List String := paragraph7 ++ paragraph8
abbrev hornsCleanse (upper placedBelow : Bool) : Bool := upper && placedBelow
abbrev atones (upperBlood placedBelow : Bool) : Bool := !(upperBlood && placedBelow)

theorem textualCase  :
    ((words.drop 11).take 8 = ["שהרי", "קרנות", "ממרקות", "אותן", "אם", "נתנן", "למטה", "כשרים"]) ∧
    (hornsCleanse true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 8 = ["אותה", "שניתן", "דמים", "למעלה", "ולא", "שניתן", "דמה", "למטה"]) ∧
    (atones true true = false ∧ atones true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpperBloodPlacedBelow
