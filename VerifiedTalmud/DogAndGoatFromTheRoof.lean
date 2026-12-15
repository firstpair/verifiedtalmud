import VerifiedTalmud.Catalog
/-! 21b:7–8. He pays full damage for the cake and half damage for the haystack. With damage 10, that is 10 for the cake and 5 for the haystack. The Gemara infers that if they fell rather than jumped, the owner is exempt: the first flag marks a jump, the second a fall. -/
namespace Talmud.DogAndGoatFromTheRoof
open Catalog

def paragraph7 : List String := ["מתני׳", "הכלב", "והגדי", "שקפצו", "מראש", "הגג", "ושברו", "את", "הכלים", "משלם", "נזק", "שלם", "מפני", "שהן", "מועדין", "הכלב", "שנטל", "חררה", "והלך", "לגדיש", "אכל", "החררה", "והדליק", "הגדיש", "על", "החררה", "משלם", "נזק", "שלם", "ועל", "הגדיש", "משלם", "חצי", "נזק:"]
def paragraph8 : List String := ["גמ׳", "טעמא", "דקפצו", "הא", "נפלו", "פטור", "אלמא", "קסבר", "תחלתו", "בפשיעה", "וסופו", "באונס", "פטור"]

def words : List String := paragraph7 ++ paragraph8
abbrev owes (onCake : Bool) (damage : Nat) : Nat := if onCake then damage else damage / 2
abbrev liable (jumped fell : Bool) : Bool := jumped && !fell

theorem textualCase  :
    ((words.drop 29).take 4 = ["ועל", "הגדיש", "משלם", "חצי"]) ∧
    (owes true 10 = 10 ∧ owes false 10 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j : Bool) :
    ((words.drop 37).take 3 = ["הא", "נפלו", "פטור"]) ∧
    (liable j true = false ∧ liable true false = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.DogAndGoatFromTheRoof
