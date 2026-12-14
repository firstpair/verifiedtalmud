import VerifiedTalmud.Catalog
/-! 26b:11. The priest sprinkles and squeezes out its blood and it atones. The flags are that the birth became certain and that the blood was sprinkled. Levi is taken as Levi ben Sisi. Once it atones for a certain obligation it may be eaten; a bird brought for an uncertainty is not eaten. -/
namespace Talmud.BirdSinOfferingWhenBirthBecameCertain
open Catalog

def words : List String := ["תני", "לוי", "כותיה", "דרב", "חטאת", "העוף", "הבאה", "על", "הספק", "אם", "משנמלקה", "נודע", "שילדה", "ודאי", "מזה", "דמה", "ומוצה", "דמה", "וכפרה", "מותרת", "באכילה"]

abbrev birdEaten (birthCertain bloodSprinkled : Bool) : Bool := birthCertain && bloodSprinkled

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 2 = ["תני", "לוי"]) else
  if p = «rav» then decide ((words.drop 2).take 2 = ["כותיה", "דרב"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 4 = ["מזה", "דמה", "ומוצה", "דמה"]) ∧
    (birdEaten true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 3 = ["וכפרה", "מותרת", "באכילה"]) ∧
    (birdEaten false s = false ∧ birdEaten true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BirdSinOfferingWhenBirthBecameCertain
