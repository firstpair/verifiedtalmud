import VerifiedTalmud.Catalog
/-! 5:2:1. The reciprocal of thirty-three and one third is three hundredths. Cross multiplication avoids rounding and scales to any number of equal batches. Separate one hundredth of the original quantity from the combined portion for the later designation. The initial remainder is two hundredths. -/
namespace Talmud.CombinedSeparationInHundredUnitLots
open Catalog

def words : List String := ["משנה:", "הָרוֹצֶה", "לְהַפְרִישׁ", "תְּרוּמָה", "וּתְרוּמַת", "מַעֲשֵׂר", "כְּאֶחָד", "נוֹטֵל", "אֶחָד", "מִשְּׁלֹשִׁים", "וְשְׁלֹשָׁה", "וּשְׁלִישׁ", "וְאוֹמֵר", "אֶחָד", "מִמֵּאָה", "מִמַּה", "שֶׁיֵּשׁ", "כָּאן", "הֲרֵי", "זֶה", "בְּצַד", "זֶה", "חוּלִין", "וּשְׁאָר", "תְּרוּמָה", "עַל", "הַכֹּל.", "וּמֵהַחוּלִין", "שֶׁיֵּשׁ", "כָּאן", "הֲרֵי", "זֶה", "בְּצַד", "זֶה", "מַעֲשֵׂר", "וּשְׁאָר", "מַעֲשֵׂר", "סָמוּךְ", "לוֹ.", "זֶה", "שֶׁעָשִׂיתִי", "מַעֲשֵׂר", "עָשׂוּי", "תְּרוּמַת", "מַעֲשֵׂר", "עָלָיו", "(וּשְׁאָר", "חַלָּה)", "וּמַעֲשֵׂר", "שֵׁנִי", "בִּצְפוֹנוֹ", "וּבִדְרוֹמוֹ", "וּמְחוּלָּל", "עַל", "הַמָּעוֹת."]

abbrev setAside70 (total part : Nat) := 100 * part = 3 * total

theorem textualCase (n p : Nat) :
    ((words.drop 7).take 5 = ["נוֹטֵל", "אֶחָד", "מִשְּׁלֹשִׁים", "וְשְׁלֹשָׁה", "וּשְׁלִישׁ"] ∧
     (words.drop 13).take 5 = ["אֶחָד", "מִמֵּאָה", "מִמַּה", "שֶׁיֵּשׁ", "כָּאן"]) ∧
    (setAside70 (100*n) p ↔ p = 3*n) := by
  refine ⟨by decide, ?_⟩
  unfold setAside70
  omega

theorem consequence (n p : Nat) :
    ((words.drop 18).take 9 = ["הֲרֵי", "זֶה", "בְּצַד", "זֶה", "חוּלִין", "וּשְׁאָר", "תְּרוּמָה", "עַל", "הַכֹּל."] ∧
     (words.drop 39).take 7 = ["זֶה", "שֶׁעָשִׂיתִי", "מַעֲשֵׂר", "עָשׂוּי", "תְּרוּמַת", "מַעֲשֵׂר", "עָלָיו"]) ∧
    (setAside70 (100*n) p → p - n = 2*n ∧ (p-n) + n = p) := by
  refine ⟨by decide, ?_⟩
  unfold setAside70
  omega

end Talmud.CombinedSeparationInHundredUnitLots
