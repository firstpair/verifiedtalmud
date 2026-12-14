import VerifiedTalmud.Catalog
/-! 62b:8. A true flag marks an act done from love or fear. The paragraph asks how the teaching fits Rava. The model records only the two rulings. -/
namespace Talmud.LoveOrFearLiability
open Catalog

def words : List String := ["אלא", "מאהבה", "ומיראה", "הניחא", "לאביי", "דאמר", "חייב", "אלא", "לרבא", "דאמר", "פטור", "מאי", "איכא", "למימר"]

abbrev abayeLiable (_fromLoveOrFear : Bool) := true
abbrev ravaLiable (fromLoveOrFear : Bool) := !fromLoveOrFear

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["לרבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 4 = ["הניחא", "לאביי", "דאמר", "חייב"]) ∧
    (abayeLiable m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["אלא", "לרבא", "דאמר", "פטור"]) ∧
    (abayeLiable m ≠ ravaLiable m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LoveOrFearLiability
