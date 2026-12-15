import VerifiedTalmud.Catalog
/-! 109b:3. The first flag marks a meal offering, the second one brought with an animal offering. A meal offering has no blood, so on its own it has nothing to do with sprinkling. The first flag marks a meal offering, the second one brought with an animal offering. Rav Pappa explains that the baraita means the meal offering of libations that comes with the animal offering, which depends on its blood. -/
namespace Talmud.MealOfferingWithTheLibations
open Catalog

def words : List String := ["מנחה", "מאי", "עבידתה", "אמר", "רב", "פפא", "מנחת", "נסכים", "הבאה", "עם", "הזבח:"]

abbrev relevantToBlood (meal accompanying : Bool) : Bool := !meal || accompanying

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["מנחה", "מאי", "עבידתה"]) ∧
    (relevantToBlood true false = false ∧ relevantToBlood false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 5 = ["מנחת", "נסכים", "הבאה", "עם", "הזבח:"]) ∧
    (relevantToBlood true true = true ∧ relevantToBlood m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MealOfferingWithTheLibations
