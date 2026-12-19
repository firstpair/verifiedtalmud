import VerifiedTalmud.Catalog
/-! 5:4:1. Vineyard. Forty-five vines. -/
namespace Talmud.VegetablesInVineyard
open Catalog

def words : List String := ["משנה:", "הַנּוֹטֵעַ", "יֶרֶק", "בְּכֶרֶם", "אוֹ", "הַמְּקַיֵים", "הֲרֵי", "זֶה", "מְקַדֵּשׁ", "אַרְבָּעִים", "וְחָמֵשׁ", "גְּפָנִים.", "אֵימָתַי", "בִּזְמַן", "שֶׁהֵן", "נְטוּעוֹת", "אַרְבַּע", "עַל", "אַרְבַּע", "אוֹ", "חָמֵשׁ", "עַל", "חָמֵשׁ.", "הָיוּ", "נְטוּעוֹת", "עַל", "שֵׁשׁ", "שֵׁשׁ", "אוֹ", "עַל", "שֶׁבַע", "שֶׁבַע", "הֲרֵי", "זֶה", "מְקַדֵּשׁ", "שֵׁשׁ", "עֶשְׂרֵה", "אָמָּה", "לְכָל", "רוּחַ", "עֲגוֹלוֹת", "וְלֹא", "מְרוּבָּעוֹת."]

abbrev vines5458 : Nat := 45

theorem textualCase  :
    ((words.drop 1).take 5 = ["הַנּוֹטֵעַ", "יֶרֶק", "בְּכֶרֶם", "אוֹ", "הַמְּקַיֵים"]) ∧
    (vines5458 = 45) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["הֲרֵי", "זֶה", "מְקַדֵּשׁ", "אַרְבָּעִים", "וְחָמֵשׁ", "גְּפָנִים."]) ∧
    (vines5458 = 45) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VegetablesInVineyard
