import VerifiedTalmud.Catalog
/-! 101a:3. The flags record a hinge now and a hinge formerly. Assume a door with a hinge now also satisfies Rava’s condition. -/
namespace Talmud.HingePresentOrPast
open Catalog

def words : List String := ["אמר", "אביי", "בשיש", "להם", "ציר", "רבא", "אמר", "בשהיה", "להן", "ציר"]

abbrev abayeCase (has _had : Bool) := has
abbrev ravaCase (has had : Bool) := has || had

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["רבא"]) else
  false

theorem textualCase (h w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אמר", "אביי", "בשיש", "להם", "ציר"]) ∧
    (abayeCase h w = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence (h w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["רבא", "אמר", "בשהיה", "להן", "ציר"]) ∧
    (abayeCase h w ≠ ravaCase h w ↔ h = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

end Talmud.HingePresentOrPast
