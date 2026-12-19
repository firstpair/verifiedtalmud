import VerifiedTalmud.Catalog
/-! 9:2:4. Still. Measuring mitzva. -/
namespace Talmud.MeasuringMitzva
open Catalog

def words : List String := ["נִמְצָא", "בְּעָלִיל", "לָעִיר", "הָיוּ", "עוֹרְפִין", "כְּדֵי", "לְקַיֵים", "בּוֹ", "מִצְוַת", "עִיסּוּק", "מְדִידָה."]

abbrev measure4764 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["נִמְצָא", "בְּעָלִיל", "לָעִיר"]) ∧
    (measure4764 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 8 = ["הָיוּ", "עוֹרְפִין", "כְּדֵי", "לְקַיֵים", "בּוֹ", "מִצְוַת", "עִיסּוּק", "מְדִידָה."]) ∧
    (measure4764 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasuringMitzva
