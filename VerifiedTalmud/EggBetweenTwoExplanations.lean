import VerifiedTalmud.Catalog
/-! 1:1:2. In the final proposal concerning eggs found inside the hen, attachment to the sinews is decisive. Keep the speakers unnamed in the two explanations. Assigning the taste argument to either speaker leaves the development argument for the other. -/
namespace Talmud.EggBetweenTwoExplanations
open Catalog

def words : List String := ["הלכה:", "בֵּיצָה", "שֶׁנּוֹלְדָה", "בְּיוֹם", "טוֹב", "כול׳.", "מַה", "טַעֲמוֹן", "דְּבֵית", "שַׁמַּי.", "מוּכֶנֶת", "הִיא", "עַל", "גַּב", "אִמָּהּ.", "מַה", "טַעֲמוֹן", "דְּבֵית", "הִלֵּל.", "נַעֲשִׂית", "כְּמוּקְצֵה", "שֶׁיָּבַשׁ", "וְלֹא", "יָדַע", "בּוֹ.", "אִילּוּ", "מוּקְצֶה", "שֶׁיָּבַשׁ", "וְלֹא", "יָדַע", "בּוֹ", "שֶׁמָּא", "אֵינוֹ", "אָסוּר.", "וְהָא", "תַנֵּי.", "הַשּׁוֹחֵט", "אֶת", "הַתַּרְנְגוֹלֶת", "וּמָצָא", "בְתוֹכָהּ", "בֵּצִים", "אַף", "עַל", "פִּי", "גְמוּרוֹת", "הֲרֵי", "אֵילּוּ", "מוּתָּרוֹת.", "רִבִּי", "חֲנַנְיָה", "וְרִבִּי", "מָנָא.", "חַד", "אָמַר.", "לֹא", "דוֹמֶה", "טַעַם", "אֲכִילָתָהּ", "מִבְּפְנִים", "לְטַעַם", "אֲכִילָתָהּ", "מִבַּחוּץ.", "וְחוֹרָנָה", "אָמַר.", "שֶׁאֵינָהּ", "נִגְמֶרֶת", "לָאֶפְרוֹחַ", "עַד", "שֶׁתֵּצֵא", "לַחוּץ.", "מָה", "הֵן", "בָּחָלָב.", "נֹאמַר.", "אִם", "הָיוּ", "מְעוּרוֹת", "לַגִּידִים", "אֲסוּרוֹת.", "וְאִם", "לָאו", "מוּתָּרוֹת."]

def disallow (attached : Bool) := attached
def explanation (firstTaste firstVoice : Bool) := firstTaste == firstVoice

theorem textualCase (first second : Bool) :
    ((words.drop 71).take 3 = ["מָה", "הֵן", "בָּחָלָב."] ∧
     (words.drop 75).take 5 = ["אִם", "הָיוּ", "מְעוּרוֹת", "לַגִּידִים", "אֲסוּרוֹת."] ∧
     (words.drop 80).take 3 = ["וְאִם", "לָאו", "מוּתָּרוֹת."]) ∧
    (disallow first ≠ disallow second ↔ first ≠ second) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases second <;> decide

theorem consequence (initial : Bool) :
    ((words.drop 53).take 2 = ["חַד", "אָמַר."] ∧
     (words.drop 57).take 2 = ["טַעַם", "אֲכִילָתָהּ"] ∧
     (words.drop 63).take 2 = ["וְחוֹרָנָה", "אָמַר."] ∧
     (words.drop 65).take 3 = ["שֶׁאֵינָהּ", "נִגְמֶרֶת", "לָאֶפְרוֹחַ"]) ∧
    (explanation initial true ≠ explanation initial false) := by
  refine ⟨by decide, ?_⟩
  cases initial <;> decide

end Talmud.EggBetweenTwoExplanations
