import VerifiedTalmud.Catalog
/-! 27a:1. The first flag marks an expert, the second one known to the public; such a physician will not risk his reputation, so treatment is permitted. Without expertise (first flag false) the permission does not apply. -/
namespace Talmud.ExpertPhysicianForTheMany
open Catalog

def words : List String := ["ברופא", "מומחה", "דכי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "אם", "היה", "מומחה", "לרבים", "מותר"]

abbrev permittedHealer (expert publicly : Bool) : Bool := expert && publicly

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 4).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["אם", "היה", "מומחה", "לרבים", "מותר"]) ∧
    (permittedHealer true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 2 = ["ברופא", "מומחה"]) ∧
    (permittedHealer false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ExpertPhysicianForTheMany
