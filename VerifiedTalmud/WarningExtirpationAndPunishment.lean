import VerifiedTalmud.Catalog
/-! 7:6:2–3. The flags mark a verse given for the warning, for extirpation and for the punishment. For the mother it gives a warning and extirpation; for the father’s wife all three. With the same flags: warning, extirpation and punishment, three in all. -/
namespace Talmud.WarningExtirpationAndPunishment
open Catalog

def paragraph2 : List String := ["הלכה:", "הַבָּא", "עַל", "הָאֵם", "כול׳.", "הַבָּא", "עַל", "אֵשֶׁת", "אָב", "כול׳.", "אַזְהָרָה", "לָבֹא", "עַל", "הָאֵם", "מְנַיִין.", "עֶרְוַת", "אִמְּךָ", "לֹא", "תְגַלֵּה.", "כָּרֵת", "מְנַיִין.", "כִּי", "כָּל", "אֲשֶׁר", "יַעֲשֶׂה", "מִכֹּל", "הַתּוֹעֵבוֹת", "הָאֵלֶּה", "וְנִכְרְתוּ", "הַנְּפָשׁוֹת", "הָעוֹשׂוֹת", "מִקֶּרֶב", "עַמָּם.", "אַזְהָרָה", "לָבֹא", "עַל", "אֵשֶׁת", "אָב", "מְנַיִין.", "עֶרְוַת", "אֵשֶׁת", "אָבִיךָ", "לֹא", "תְגַלֵּה.", "כָּרֵת", "מְנַיִין.", "כִּי", "כָּל", "אֲשֶׁר", "יַעֲשֶׂה", "וגו׳.", "עוֹנֶשׁ", "מְנַיִין.", "וְאִישׁ", "אֲשֶׁר", "יִשְׁכַּב", "אֶת", "אֵשֶׁת", "אָבִיו", "עֶרְוַת", "אָבִיו", "גִּלָּה", "מוֹת", "יוּמְתוּ", "וגו׳."]
def paragraph3 : List String := ["הַבָּא", "עַל", "כַּלָּתוֹ", "כול׳.", "אַזְהָרָה", "לָבֹא", "עַל", "כַּלָּתוֹ", "מְנַיִין.", "עֶרְוַת", "כַּלָּתְךָ", "לֹא", "תְגַלֵּה.", "כָּרֵת", "מְנַיִין.", "כִּי", "כָּל", "אִישׁ", "אֲשֶׁר", "יַעֲשֶׂה", "מִכֹּל", "הַתּוֹעֵבוֹת", "הָאֵלֶּה", "וְנִכְרְתוּ.", "עוֹנֶשׁ", "מְנַיִין.", "וְאִישׁ", "אֲשֶׁר", "יִשְׁכַּב", "אֶת", "כַּלָּתוֹ", "וגו׳."]

def words : List String := paragraph2 ++ paragraph3
abbrev sources (warning extirpation punishment : Bool) : Nat := (if warning then 1 else 0) + (if extirpation then 1 else 0) + (if punishment then 1 else 0)

theorem textualCase  :
    ((words.drop 33).take 11 = ["אַזְהָרָה", "לָבֹא", "עַל", "אֵשֶׁת", "אָב", "מְנַיִין.", "עֶרְוַת", "אֵשֶׁת", "אָבִיךָ", "לֹא", "תְגַלֵּה."]) ∧
    (sources true true false = 2 ∧ sources true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 69).take 9 = ["אַזְהָרָה", "לָבֹא", "עַל", "כַּלָּתוֹ", "מְנַיִין.", "עֶרְוַת", "כַּלָּתְךָ", "לֹא", "תְגַלֵּה."]) ∧
    (sources true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WarningExtirpationAndPunishment
