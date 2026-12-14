import VerifiedTalmud.Catalog
/-! 9:5:7. The first flag says the straw was put to the use (steeped in mud, put in a pillow), the second that the use was completed (kneaded, slept on). Steeped straw loses its character only once kneaded. Straw put in a pillow loses its character once he has slept on it; without use, completion alone does nothing. -/
namespace Talmud.SabbaticalStrawInMudAndPillow
open Catalog

def words : List String := ["תֶּבֶן", "שֶׁל", "שְׁבִיעִית", "אֵין", "שׁוֹרִין", "אוֹתוֹ", "בְּטִיט.", "שָׁרִיָין", "בְּטִיט", "בָּטֵל", "וְהוּא", "שֶׁגְּבָלוֹ.", "תֶּבֶן", "שֶׁל", "שְׁבִיעִית", "אֵין", "נוֹתְנִין", "אוֹתוֹ", "בְכָר.", "נְתָנוֹ", "בְכָר", "בָּטֵל", "וְהוּא", "שֶׁיָּשַׁן", "עָלָיו."]

abbrev voided (used completed : Bool) : Bool := used && completed

theorem textualCase  :
    ((words.drop 7).take 5 = ["שָׁרִיָין", "בְּטִיט", "בָּטֵל", "וְהוּא", "שֶׁגְּבָלוֹ."]) ∧
    (voided true true = true ∧ voided true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 19).take 6 = ["נְתָנוֹ", "בְכָר", "בָּטֵל", "וְהוּא", "שֶׁיָּשַׁן", "עָלָיו."]) ∧
    (voided true s = s ∧ voided false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SabbaticalStrawInMudAndPillow
