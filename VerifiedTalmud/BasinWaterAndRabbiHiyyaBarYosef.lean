import VerifiedTalmud.Catalog
/-! 21a:10. The view is the same as that of Rabbi Ḥiyya bar Yosef. The first flag marks the day’s service, the second the time after sunset. For the day’s service the water is disqualified once the sun sets. -/
namespace Talmud.BasinWaterAndRabbiHiyyaBarYosef
open Catalog

def words : List String := ["[אי", "הכי]", "היינו", "דרבי", "חייא", "בר", "יוסף"]

abbrev waterDisqualified (dayService pastSunset : Bool) : Bool := dayService && pastSunset
abbrev sameAs : Person := «rav-hiyya-b-yosef»

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 3).take 4 = ["דרבי", "חייא", "בר", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 2).take 3 = ["היינו", "דרבי", "חייא"]) ∧
    (sameAs = «rav-hiyya-b-yosef») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 3).take 4 = ["דרבי", "חייא", "בר", "יוסף"]) ∧
    (waterDisqualified true true = true ∧ waterDisqualified d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BasinWaterAndRabbiHiyyaBarYosef
