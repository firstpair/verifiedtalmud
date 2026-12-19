import VerifiedTalmud.Catalog
/-! 21b:9. The flag says whether jumped. Exempt. -/
namespace Talmud.DogJumpedFromRoof
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "הכלב", "והגדי", "שקפצו", "מראש", "הגג", "ושברו", "את", "הכלים", "משלם", "נזק", "שלם", "נפלו", "פטורין", "הניחא", "למ\"ד", "תחלתו", "בפשיעה", "וסופו", "באונס", "פטור", "אלא", "למ\"ד", "חייב", "מאי", "איכא", "למימר"]

abbrev liable4921 (jumped : Bool) : Bool := jumped

theorem textualCase  :
    ((words.drop 3).take 11 = ["הכלב", "והגדי", "שקפצו", "מראש", "הגג", "ושברו", "את", "הכלים", "משלם", "נזק", "שלם"]) ∧
    (liable4921 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 2 = ["נפלו", "פטורין"]) ∧
    (liable4921 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DogJumpedFromRoof
