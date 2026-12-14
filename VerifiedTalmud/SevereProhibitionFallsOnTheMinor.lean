import VerifiedTalmud.Catalog
/-! 2:3:3–4. The first flag says the minor prohibition, ṭevel, came first; the second that a severe prohibition came after it. A severe prohibition falls on a minor one, but not the reverse. The idolatry came first, so ṭevel does not take effect; had he smoothed it first, he would be flogged for both. -/
namespace Talmud.SevereProhibitionFallsOnTheMinor
open Catalog

def paragraph3 : List String := ["(עִירֵס)", "אַרְבָּעַת", "רְבָעִים", "בִּפְנֵי", "עַצְמָן", "וְחִימְּצָן.", "וְאַרְבָּעַת", "רְבָעִים", "בִּפְנֵי", "עַצְמָן", "וְעִירְבָן.", "אִם", "הִתְרוּ", "בוֹ", "מִשּׁוּם", "הָאוֹכֵל", "טֵבֵל.", "אֵינוֹ", "לוֹקֶה.", "מִשׁוּם", "הָאוֹכֵל", "חָמֵץ", "בַּפֶּסַח.", "לוֹקֶה.", "אִיסּוּר", "חָמוּר", "חָל", "עַל", "אִיסּוּר", "קַל.", "וְאֵין", "אִיסּוּר", "קַל", "חָל", "עַל", "אִיסּוּר", "חָמוּר.", "אֲבָל", "אִם", "עִירְבָן", "וְאַחַר", "כָּךְ", "חִימְּצָן.", "אִם", "הִתְרוּ", "בוֹ", "מִשּׁוּם", "הָאוֹכֵל", "טֵבֵל.", "לוֹקֶה.", "מִשׁוּם", "הָאוֹכֵל", "חָמֵץ", "בַּפֶּסַח.", "לוֹקֶה.", "אִיסּוּר", "חָמוּר", "חָל", "עַל", "אִיסּוּר", "קַל.", "וְאֵין", "אִיסּוּר", "קַל", "חָל", "עַל", "אִיסּוּר", "חָמוּר."]
def paragraph4 : List String := ["עָשָׂה", "כְרִי", "וְהִשְׁתַּחֲוֶוה", "לוֹ", "וּמִירְחוֹ", "וְאַחַר", "כָּךְ", "אֲכָלוֹ.", "אִם", "הִתְרוּ", "בוֹ", "מִשּׁוּם", "אוֹכֵל", "טֵבֵל.", "אֵינוֹ", "לוֹקֶה.", "מִשׁוּם", "הָאוֹכֵל", "עֲבוֹדָה", "זָרָה.", "לוֹקֶה.", "אִיסּוּר", "חָמוּר", "חָל", "עַל", "אִיסּוּר", "קַל.", "וְאֵין", "אִיסּוּר", "קַל", "חָל", "עַל", "אִיסּוּר", "חָמוּר.", "[אֲבָל", "אִם", "מִירְחוֹ", "וְאַחַר", "כָּךְ", "הִשְׁתַּחֲוֶה", "לוֹ.", "אִם", "הִתְרוּ", "בוֹ", "מִשּׁוּם", "אוֹכֵל", "טֵבֵל.", "לוֹקֶה.", "מִשׁוּם", "עֲבוֹדָה", "זָרָה.", "לוֹקֶה.", "אִיסּוּר", "חָמוּר", "חָל", "עַל", "אִיסּוּר", "קַל.", "וְאֵין", "אִיסּוּר", "קַל", "חָל", "עַל", "אִיסּוּר", "חָמוּר.]"]

def words : List String := paragraph3 ++ paragraph4
abbrev minorApplies (minorFirst severeLater : Bool) := minorFirst || !severeLater

theorem textualCase (s : Bool) :
    ((words.drop 11).take 8 = ["אִם", "הִתְרוּ", "בוֹ", "מִשּׁוּם", "הָאוֹכֵל", "טֵבֵל.", "אֵינוֹ", "לוֹקֶה."]) ∧
    (minorApplies false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 68).take 8 = ["עָשָׂה", "כְרִי", "וְהִשְׁתַּחֲוֶוה", "לוֹ", "וּמִירְחוֹ", "וְאַחַר", "כָּךְ", "אֲכָלוֹ."]) ∧
    (minorApplies true s = true ∧ minorApplies false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SevereProhibitionFallsOnTheMinor
