import VerifiedTalmud.Catalog
/-! 10b:1–2. Initially assume that signing below another witness entails letting that person sign first. Exclude an unfilled space. A space originally left for an elder permits the observed order without prior endorsement. The challenge asks why that possibility would be excluded here. -/
namespace Talmud.SpaceReservedForASeniorWitness
open Catalog

def paragraph1 : List String := ["דאי", "לאו", "דכותי", "חבר", "הוה", "לא", "מחתים", "ליה", "מקמיה", "אי", "הכי", "אפילו", "שאר", "שטרות", "נמי"]
def paragraph2 : List String := ["אלא", "אמרינן", "רווחא", "שבק", "למאן", "דקשיש", "מיניה", "הכא", "נמי", "רווחא", "שבק", "למאן", "דקשיש", "מיניה"]

def words : List String := paragraph1 ++ paragraph2
abbrev explainsOrder (trusted reserved : Bool) := trusted || reserved
abbrev forcesTrust (reserved : Bool) := ∀ t : Bool, explainsOrder t reserved = true → t = true

theorem textualCase  :
    ((words.drop 0).take 9 = ["דאי", "לאו", "דכותי", "חבר", "הוה", "לא", "מחתים", "ליה", "מקמיה"]) ∧
    (forcesTrust false) := by
  refine ⟨by decide, ?_⟩
  intro t h; cases t <;> simp_all [explainsOrder]

theorem consequence (r : Bool) :
    ((words.drop 17).take 5 = ["רווחא", "שבק", "למאן", "דקשיש", "מיניה"] ∧
     (words.drop 22).take 7 = ["הכא", "נמי", "רווחא", "שבק", "למאן", "דקשיש", "מיניה"]) ∧
    (forcesTrust r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SpaceReservedForASeniorWitness
