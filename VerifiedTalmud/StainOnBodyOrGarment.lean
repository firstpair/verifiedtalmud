import VerifiedTalmud.Catalog
/-! 57b:19. A true flag places the doubtful stain on her body and a false flag on her garment. Only doubtful cases are modeled. Compare two doubtful stains by location alone. -/
namespace Talmud.StainOnBodyOrGarment
open Catalog

def words : List String := ["אמר", "מר", "על", "בשרה", "ספק", "טמא", "ספק", "טהור", "טמא", "על", "חלוקה", "ספק", "טמא", "ספק", "טהור", "טהור"]

abbrev impure (onBody : Bool) := onBody

theorem textualCase (b : Bool) :
    ((words.drop 2).take 7 = ["על", "בשרה", "ספק", "טמא", "ספק", "טהור", "טמא"]) ∧
    (impure b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 9).take 7 = ["על", "חלוקה", "ספק", "טמא", "ספק", "טהור", "טהור"]) ∧
    (impure a ≠ impure b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.StainOnBodyOrGarment
