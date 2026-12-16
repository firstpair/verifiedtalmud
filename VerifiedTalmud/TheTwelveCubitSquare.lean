import VerifiedTalmud.Catalog
/-! 6:2:2. The aligned edition renders the category as a large house. Use the two specified lengths in cubits to compute its rectangular area. An eight by eighteen rectangle preserves the area while failing the stated twelve by twelve specification. -/
namespace Talmud.TheTwelveCubitSquare
open Catalog

def words : List String := ["הלכה:", "הַמּוֹכֵר", "מָקוֹם", "לַחֲבֵירוֹ", "כול׳.", "תַּנֵּא.", "קַנְטָר", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "שְׁתֵּים", "עֶשְׂרֵה", "עַל", "שְׁתֵּים", "עֶשְׂרֵה."]

abbrev dimensions997 (w d : Nat) := w = 12 ∧ d = 12

theorem textualCase (w d : Nat) :
    ((words.drop 6).take 9 = ["קַנְטָר", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "שְׁתֵּים", "עֶשְׂרֵה", "עַל", "שְׁתֵּים", "עֶשְׂרֵה."]) ∧
    (dimensions997 w d → w * d = 144) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl, rfl⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["שְׁתֵּים", "עֶשְׂרֵה", "עַל", "שְׁתֵּים", "עֶשְׂרֵה."]) ∧
    (8 * 18 = 12 * 12 ∧ ¬ dimensions997 8 18) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwelveCubitSquare
