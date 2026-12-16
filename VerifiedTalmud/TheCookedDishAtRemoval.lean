import VerifiedTalmud.Catalog
/-! 5:3:10. Use the order bread, oil, wine, spices, cooked dish. True means further removal is required. Wine and spices count as already removed. The remaining entry is the cooked dish. The House of Shammai requires removal and the House of Hillel exempts it. -/
namespace Talmud.TheCookedDishAtRemoval
open Catalog

def words : List String := ["הַכֹּל", "מוֹדִין", "בְּפַת", "וְשֶׁמֶן", "שֶׁהוּא", "צָרִיךְ", "לְבָעֵר.", "בְּיַיִן", "וּבְתַבְלִין", "שֶׁהוּא", "כִמְבוּעָר.", "מַה", "פְלִיגִין", "בְּתַבְשִׁיל", "בֵּית", "שַׁמַּי", "אוֹמְרִים", "צָרִיךְ", "לְבָעֵר.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "אֵין", "צָרִיךְ", "לְבָעֵר."]

abbrev removal391 (shammai : Bool) := [true,true,false,false,shammai]

theorem textualCase (s : Bool) :
    ((words.drop 0).take 11 = ["הַכֹּל", "מוֹדִין", "בְּפַת", "וְשֶׁמֶן", "שֶׁהוּא", "צָרִיךְ", "לְבָעֵר.", "בְּיַיִן", "וּבְתַבְלִין", "שֶׁהוּא", "כִמְבוּעָר."]) ∧
    ((removal391 s).take 4 = [true,true,false,false]) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 11).take 14 = ["מַה", "פְלִיגִין", "בְּתַבְשִׁיל", "בֵּית", "שַׁמַּי", "אוֹמְרִים", "צָרִיךְ", "לְבָעֵר.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "אֵין", "צָרִיךְ", "לְבָעֵר."]) ∧
    ((removal391 true).drop 4 = [true] ∧ (removal391 false).drop 4 = [false]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheCookedDishAtRemoval
