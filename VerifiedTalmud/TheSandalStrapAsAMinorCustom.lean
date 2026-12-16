import VerifiedTalmud.Catalog
/-! 74b:1. Rava bar Yitzḥak reports Rav’s example across the page break. The question on 74a concerns coercion directed at religious observance. This test records only the scope of the discussion of minor customs. The example treats the strap as a minor customary distinction. Public and private are contrasted in the preceding report even outside a general decree. -/
namespace Talmud.TheSandalStrapAsAMinorCustom
open Catalog

def words : List String := ["אפילו", "לשנויי", "ערקתא", "דמסאנא"]

abbrev scope818 (inPublic persecution minor : Bool) := (inPublic || persecution) && minor

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 4 = ["אפילו", "לשנויי", "ערקתא", "דמסאנא"]) else
  false

theorem textualCase (p g : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["אפילו", "לשנויי", "ערקתא", "דמסאנא"]) ∧
    (scope818 p g true = true ↔ p = true ∨ g = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["אפילו", "לשנויי", "ערקתא", "דמסאנא"]) ∧
    (scope818 true g true ≠ scope818 false g true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheSandalStrapAsAMinorCustom
