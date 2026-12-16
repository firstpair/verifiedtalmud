import VerifiedTalmud.Catalog
/-! 5:1:7. Take the local observations as reported in the exchange. Neither speaker is named in these lines. Compare years to production for the two sites in the exchange only. -/
namespace Talmud.TiberiasAndSepphorisHarvests
open Catalog

def words : List String := ["אָמְרוּ", "לוֹ", "וַהֲרֵי", "עִמָּךְ", "בְּטִיבֵּרִיָּא", "וְהֵן", "עוֹשׂוֹת", "לְשָׁנָה", "אַחַת.", "אָמַר", "לָהֶן", "וַהֲרֵי", "עִמָּכֶם", "בְּצִיפּוֹרִין", "וְהֵן", "עוֹשׂוֹת", "לִשְׁתֵּי", "שָׁנִים."]

abbrev years1199 (sepphoris : Bool) : Nat := if sepphoris then 2 else 1

theorem textualCase  :
    ((words.drop 4).take 5 = ["בְּטִיבֵּרִיָּא", "וְהֵן", "עוֹשׂוֹת", "לְשָׁנָה", "אַחַת."] ∧
     (words.drop 13).take 5 = ["בְּצִיפּוֹרִין", "וְהֵן", "עוֹשׂוֹת", "לִשְׁתֵּי", "שָׁנִים."]) ∧
    (years1199 true = 2 * years1199 false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 5).take 4 = ["וְהֵן", "עוֹשׂוֹת", "לְשָׁנָה", "אַחַת."] ∧
     (words.drop 14).take 4 = ["וְהֵן", "עוֹשׂוֹת", "לִשְׁתֵּי", "שָׁנִים."]) ∧
    (¬ (n = years1199 false ∧ n = years1199 true)) := by
  refine ⟨by decide, ?_⟩
  simp [years1199] <;> omega

end Talmud.TiberiasAndSepphorisHarvests
