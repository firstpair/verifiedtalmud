import VerifiedTalmud.Catalog
/-! 56a:5. In every case where the husband’s marriage entitles her; the first flag marks that, the second a special bar to the yavam. The yavam does not either. -/
namespace Talmud.YavamFeedsWhereTheHusbandFeeds
open Catalog

def words : List String := ["ואזדא", "שמואל", "לטעמיה", "דאמר", "רב", "נחמן", "אמר", "שמואל", "כל", "שהבעל", "מאכיל", "יבם", "מאכיל", "וכל", "שאין", "הבעל", "מאכיל", "יבם", "אינו", "מאכיל"]

abbrev yavamFeeds (husbandFeeds yavamBlocked : Bool) := husbandFeeds && !yavamBlocked

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 3 = ["דאמר", "רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 3 = ["אמר", "שמואל", "כל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 5 = ["כל", "שהבעל", "מאכיל", "יבם", "מאכיל"]) ∧
    (yavamFeeds true false = true ∧ yavamFeeds false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 7 = ["וכל", "שאין", "הבעל", "מאכיל", "יבם", "אינו", "מאכיל"]) ∧
    (yavamFeeds false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.YavamFeedsWhereTheHusbandFeeds
