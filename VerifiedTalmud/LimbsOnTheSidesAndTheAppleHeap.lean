import VerifiedTalmud.Catalog
/-! 28b:9–10. Places: 0 left on the fire, 1 the sides of the altar, 2 arranged on the surrounding ledge and the ramp. Paragraph numbers are the Hebrew ones; the English here is shifted by one paragraph after the chapter-closing line at 28b:7. First flag: it is a Festival; second: the heap’s size in kor, at times about 300. On Festivals it was not cleared because it adorned the altar. -/
namespace Talmud.LimbsOnTheSidesAndTheAppleHeap
open Catalog

def paragraph9 : List String := ["האברים", "והפדרים", "שלא", "נתעכלו", "מבערב", "סולקין", "אותן", "על", "צדי", "המזבח", "אם", "אין", "צדדים", "מחזיקין", "סודרים", "אותם", "בסובב", "על", "הכבש"]
def paragraph10 : List String := ["החלו", "מעלין", "באפר", "על", "גב", "תפוח", "תפוח", "היה", "באמצע", "המזבח", "פעמים", "שהיו", "עליו", "כשלש", "מאות", "כור", "וברגלים", "לא", "היו", "מדשנין", "אותו", "מפני", "שהוא", "נוי", "למזבח", "ומימיו"]

def words : List String := paragraph9 ++ paragraph10
abbrev placeOf (consumed sidesHold : Bool) : Nat := if consumed then 0 else if sidesHold then 1 else 2
abbrev clearHeap (festival : Bool) (kor : Nat) : Bool := !festival && decide (0 < kor)

theorem textualCase  :
    ((words.drop 10).take 9 = ["אם", "אין", "צדדים", "מחזיקין", "סודרים", "אותם", "בסובב", "על", "הכבש"]) ∧
    (placeOf true true = 0 ∧ placeOf true false = 0 ∧ placeOf false true = 1 ∧ placeOf false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 11 = ["פעמים", "שהיו", "עליו", "כשלש", "מאות", "כור", "וברגלים", "לא", "היו", "מדשנין", "אותו"]) ∧
    (clearHeap false 300 = true ∧ clearHeap true 300 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimbsOnTheSidesAndTheAppleHeap
