import VerifiedTalmud.Catalog
/-! 8:8:1. The flag says whose view; wine first. Food first. -/
namespace Talmud.WineAfterTheMeal
open Catalog

def words : List String := ["משנה:", "בָּא", "לָהֶן", "יַיִן", "אַחַר", "הַמָּזוֹן", "וְאֵין", "שָׁם", "אֶלָּא", "אוֹתוֹ", "הַכּוֹס.", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "מְבָרֵךְ", "עַל", "הַיַּיִן", "וְאַחַר", "כַּךְ", "מְבָרֵךְ", "עַל", "הַמָּזוֹן.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "מְבָרֵךְ", "עַל", "הַמָּזוֹן", "וְאַחַר", "כַּךְ", "מְבָרֵךְ", "עַל", "הַיַּיִן.", "עוֹנִין", "אָמֵן", "אַחַר", "יִשְׂרָאֵל", "מְבָרֵךְ", "וְאֵין", "עוֹנִין", "אָמֵן", "אַחַר", "כּוּתִי", "מְבָרֵךְ", "עַד", "שֶׁיִּשְׁמַע", "כָּל", "הַבְּרָכָה."]

abbrev wineFirst4249 (shammai : Bool) : Bool := shammai

theorem textualCase  :
    ((words.drop 11).take 11 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִים", "מְבָרֵךְ", "עַל", "הַיַּיִן", "וְאַחַר", "כַּךְ", "מְבָרֵךְ", "עַל", "הַמָּזוֹן."]) ∧
    (wineFirst4249 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 11 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "מְבָרֵךְ", "עַל", "הַמָּזוֹן", "וְאַחַר", "כַּךְ", "מְבָרֵךְ", "עַל", "הַיַּיִן."]) ∧
    (wineFirst4249 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineAfterTheMeal
