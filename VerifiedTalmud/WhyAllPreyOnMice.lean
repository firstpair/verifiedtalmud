import VerifiedTalmud.Catalog
/-! 13a:24. The first flag marks an evil nature, the second a mouse. The answer is that their nature is evil. The teacher abbreviated ר״א is left unnamed, since the abbreviation could stand for Eliezer or Elazar. The first flag marks food the mouse can eat, the second a garment. Rava says they gnaw even garments, which they cannot eat. -/
namespace Talmud.WhyAllPreyOnMice
open Catalog

def words : List String := ["שאלו", "תלמידיו", "את", "ר\"א", "מפני", "מה", "הכל", "מושלים", "בעכברים", "מפני", "שסורן", "רע", "מאי", "היא", "רבא", "אמר", "אפילו", "גלימי", "גייצי"]

abbrev dominated (evilNature mouse : Bool) : Bool := mouse && evilNature
abbrev gnaws (edible garment : Bool) : Bool := edible || garment

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 3 = ["רבא", "אמר", "אפילו"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 8 = ["מפני", "מה", "הכל", "מושלים", "בעכברים", "מפני", "שסורן", "רע"]) ∧
    (dominated true true = true ∧ dominated false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 5 = ["רבא", "אמר", "אפילו", "גלימי", "גייצי"]) ∧
    (gnaws false true = true ∧ gnaws e false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WhyAllPreyOnMice
