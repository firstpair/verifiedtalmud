import VerifiedTalmud.Catalog
/-! 21a:10. A true flag means the animal turned its head to eat. Shmuel exempts in both cases. -/
namespace Talmud.TurningAnimalBenefit
open Catalog

def words : List String := ["כיצד", "משלמת", "מה", "שנהנית", "וכו':", "אמר", "רב", "ובמחזרת", "ושמואל", "אמר", "אפילו", "מחזרת", "נמי", "פטור"]

abbrev ravPays (turns : Bool) := turns
abbrev shmuelPays (_turns : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "ובמחזרת"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["ושמואל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 3 = ["אמר", "רב", "ובמחזרת"]) ∧
    (ravPays t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 4 = ["אפילו", "מחזרת", "נמי", "פטור"]) ∧
    (ravPays t ≠ shmuelPays t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TurningAnimalBenefit
