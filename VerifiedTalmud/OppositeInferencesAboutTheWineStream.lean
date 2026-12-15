import VerifiedTalmud.Catalog
/-! 72b:3–5. The coordinates record prohibition at the source, in the intervening stream, and at the destination. The interruption answers the initial source objection. The latter inference reverses the first. Exhibit two different stream assignments with the same observed endpoints. -/
namespace Talmud.OppositeInferencesAboutTheWineStream
open Catalog

def paragraph3 : List String := ["ת\"ש", "המערה", "מכלי", "לכלי", "את", "שמערה", "ממנו", "מותר", "הא", "דביני", "ביני", "אסור", "ש\"מ", "נצוק", "חיבור"]
def paragraph4 : List String := ["אי", "נצוק", "חיבור", "אפילו", "דגויה", "דמנא", "נמי", "ליתסר", "הא", "לא", "קשיא", "דקא", "מקטיף", "קטופי", "מ\"מ", "נצוק", "חיבור"]
def paragraph5 : List String := ["ולטעמיך", "אימא", "סיפא", "את", "שעירה", "לתוכו", "הוא", "דאסיר", "הא", "דביני", "ביני", "שרי", "אלא", "מהא", "ליכא", "למשמע", "מינה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev compatible (streamForbidden : Bool) := (false,streamForbidden,true)
abbrev endpoints (v : Bool × Bool × Bool) := (v.1,v.2.2)

theorem textualCase  :
    ((words.drop 4).take 8 = ["את", "שמערה", "ממנו", "מותר", "הא", "דביני", "ביני", "אסור"] ∧
     (words.drop 26).take 3 = ["דקא", "מקטיף", "קטופי"]) ∧
    ((compatible true).1 = false ∧ (compatible true).2.1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 9 = ["את", "שעירה", "לתוכו", "הוא", "דאסיר", "הא", "דביני", "ביני", "שרי"] ∧
     (words.drop 44).take 5 = ["אלא", "מהא", "ליכא", "למשמע", "מינה"]) ∧
    (compatible true ≠ compatible false ∧ endpoints (compatible true) = endpoints (compatible false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OppositeInferencesAboutTheWineStream
