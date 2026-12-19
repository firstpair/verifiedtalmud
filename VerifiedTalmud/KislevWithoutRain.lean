import VerifiedTalmud.Catalog
/-! 1:5:1. Fasts decreed. Three. -/
namespace Talmud.KislevWithoutRain
open Catalog

def words : List String := ["משנה:", "הִגִּיעַ", "רֹאשׁ", "חֹדֶשׁ", "כִּסְלֵיו", "וְלֹא", "יָרְדוּ", "גְשָׁמִים", "בֵּית", "דִּין", "גּוֹזְרִין", "שָׁלשׁ", "תַּעֲנִיוֹת", "עַל", "הַצִּיבּוּר.", "אוֹכְלִין", "וְשׁוֹתִין", "מִשֶּׁחָשֵׁיכָה", "וּמוּתָּרִין", "בִּמְלָאכָה", "וּבִרְחִיצָה", "וּבְסִיכָה", "וּבִנְעִילַת", "הַסַּנְדָּל", "וּבְתַשְׁמִישׁ", "הַמִּטָּה:"]

abbrev fasts4264 : Nat := 3

theorem textualCase  :
    ((words.drop 1).take 7 = ["הִגִּיעַ", "רֹאשׁ", "חֹדֶשׁ", "כִּסְלֵיו", "וְלֹא", "יָרְדוּ", "גְשָׁמִים"]) ∧
    (fasts4264 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["בֵּית", "דִּין", "גּוֹזְרִין", "שָׁלשׁ", "תַּעֲנִיוֹת", "עַל", "הַצִּיבּוּר."]) ∧
    (fasts4264 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KislevWithoutRain
