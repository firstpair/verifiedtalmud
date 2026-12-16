import VerifiedTalmud.Catalog
/-! 5:7:2. Compare only the two stated directions between unequal towns. The initial wording in paragraph one is symmetric. The correction inserts the negative for the travelers from the smaller town. The correction removes the introductory how. A claim allowing both directions fits the opening wording alone. Keep the separate illustration involving placement of an eruv outside this comparison. -/
namespace Talmud.TheCorrectionForTheSmallerTown
open Catalog

def words : List String := ["הלכה:", "פיס׳.", "אַנְשֵׁי", "עִיר", "גְּדוֹלָה", "מְהַלְּכִין", "אֶת", "כָּל", "עִיר", "קְטַנָּה", "כול׳.", "כֵּינִי", "מַתְנִיתָא.", "אַנְשֵׁי", "עִיר", "גְּדוֹלָה", "מְהַלְּכִין", "אֶת", "כָּל", "הָעִיר", "קְטַנָּה.", "אַנְשֵׁי", "הָעִיר", "קְטַנָּה", "אֵינָן", "מְהַלְּכִין", "אֶת", "כָּל", "עִיר", "גְּדוֹלָה.", "כֵּיצַד.", "לֵית", "כָּאן", "כֵּיצַד."]

abbrev entire1046 (corrected fromLarge : Bool) := !corrected || fromLarge

theorem textualCase (l : Bool) :
    ((words.drop 13).take 8 = ["אַנְשֵׁי", "עִיר", "גְּדוֹלָה", "מְהַלְּכִין", "אֶת", "כָּל", "הָעִיר", "קְטַנָּה."] ∧
     (words.drop 21).take 9 = ["אַנְשֵׁי", "הָעִיר", "קְטַנָּה", "אֵינָן", "מְהַלְּכִין", "אֶת", "כָּל", "עִיר", "גְּדוֹלָה."]) ∧
    (entire1046 false l ≠ entire1046 true l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    ((words.drop 30).take 4 = ["כֵּיצַד.", "לֵית", "כָּאן", "כֵּיצַד."]) ∧
    (entire1046 c true = true ∧ entire1046 c false = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheCorrectionForTheSmallerTown
