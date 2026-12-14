import VerifiedTalmud.Catalog
/-! 14a:3. Restrict the search to this list and the other chapter invoked for the ark. Assume both items are absent locally. Each can be accounted for in the other chapter. -/
namespace Talmud.OmissionsAcrossChapters
open Catalog

def words : List String := ["ותסברא", "מה", "אלו", "דווקא", "הוא", "והא", "שייר", "לה", "תיבה", "אי", "משום", "תיבה", "לאו", "שיורא", "הוא", "משום", "דקא", "חשיב", "לה", "באידך", "פרקא", "השתא", "דאתית", "להכי", "עשרים", "וארבעה", "נמי", "לאו", "שיורא", "הוא", "דקתני", "לה", "באידך", "פירקא"]

abbrev omitted (here elsewhere : Bool) := !here && !elsewhere

theorem textualCase (other : Bool) :
    ((words.drop 9).take 12 = ["אי", "משום", "תיבה", "לאו", "שיורא", "הוא", "משום", "דקא", "חשיב", "לה", "באידך", "פרקא"]) ∧
    (omitted false other = true ↔ other = false) := by
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem consequence (ark blessings : Bool) :
    ((words.drop 24).take 10 = ["עשרים", "וארבעה", "נמי", "לאו", "שיורא", "הוא", "דקתני", "לה", "באידך", "פירקא"]) ∧
    ((omitted false ark = false ∧ omitted false blessings = false) ↔ (ark = true ∧ blessings = true)) := by
  refine ⟨by decide, ?_⟩
  cases ark <;> cases blessings <;> decide

end Talmud.OmissionsAcrossChapters
