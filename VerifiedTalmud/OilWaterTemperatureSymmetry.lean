import VerifiedTalmud.Catalog
/-! 40b:7. For the threshold reported by Rav Yehudah in Shmuel’s name, changing the liquid alone cannot change the result. With the same heating context, different classifications require and suffice for different threshold outcomes. -/
namespace Talmud.OilWaterTemperatureSymmetry
open Catalog

def words : List String := ["א\"ר", "יהודה", "אמר", "שמואל", "אחד", "שמן", "ואחד", "מים", "יד", "סולדת", "בו", "אסור", "אין", "יד", "סולדת", "בו", "מותר", "והיכי", "דמי", "יד", "סולדת", "בו", "אמר", "רחבא", "כל", "שכריסו", "של", "תינוק", "נכוית"]

def prohibited (oil hot : Bool) := (oil && hot) || (!oil && hot)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 3 = ["יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  if p = «rahava» then decide ((words.drop 23).take 1 = ["רחבא"]) else
  false

theorem textualCase (liquid hot : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rahava» = true ∧
     (words.drop 4).take 4 = ["אחד", "שמן", "ואחד", "מים"] ∧
     (words.drop 8).take 4 = ["יד", "סולדת", "בו", "אסור"]) ∧
    (prohibited liquid hot = prohibited (!liquid) hot) := by
  refine ⟨by decide, ?_⟩
  cases liquid <;> cases hot <;> decide

theorem consequence (oilHot waterHot : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rahava» = true ∧
     (words.drop 11).take 6 = ["אסור", "אין", "יד", "סולדת", "בו", "מותר"]) ∧
    (prohibited true oilHot ≠ prohibited false waterHot ↔ oilHot ≠ waterHot) := by
  refine ⟨by decide, ?_⟩
  cases oilHot <;> cases waterHot <;> decide

end Talmud.OilWaterTemperatureSymmetry
