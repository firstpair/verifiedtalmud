import VerifiedTalmud.Catalog
/-! 16:7:1. The flag says whether a Jewish minor. Not allowed. -/
namespace Talmud.GentileExtinguishing
open Catalog

def words : List String := ["משנה:", "נָכְרִי", "שֶׁבָּא", "לְכַבּוֹת", "אֵין", "אוֹמְרִים", "לוֹ", "כַּבֵּה", "אוֹ", "אַל", "תְּכַבֶּה", "מִפְּנֵי", "שֶׁאֵין", "שְׁבִיתָתוֹ", "עָלֵיךָ.", "אֲבָל", "קָטָן", "שֶׁבָּא", "לְכַבּוֹת", "אֵין", "שׁוֹמְעִין", "לוֹ", "שֶכֵּן", "שֶׁשְּׁבִיתָתוֹ", "עָלֵיךָ:"]

abbrev heeded4152 (minor : Bool) : Bool := minor

theorem textualCase  :
    ((words.drop 1).take 10 = ["נָכְרִי", "שֶׁבָּא", "לְכַבּוֹת", "אֵין", "אוֹמְרִים", "לוֹ", "כַּבֵּה", "אוֹ", "אַל", "תְּכַבֶּה"]) ∧
    (heeded4152 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 7 = ["אֲבָל", "קָטָן", "שֶׁבָּא", "לְכַבּוֹת", "אֵין", "שׁוֹמְעִין", "לוֹ"]) ∧
    (heeded4152 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileExtinguishing
