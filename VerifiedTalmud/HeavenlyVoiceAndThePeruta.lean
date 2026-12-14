import VerifiedTalmud.Catalog
/-! 1:1:22–23. Before the heavenly voice a person chose one House with its leniencies and stringencies; afterwards the choice is gone. Rabbi Bivi, who reports where the voice went out, is not identified here. Multiply eight perutot to the issar by twenty-four issars to the dinar. The list taught by Rabbi Ḥiyya gives its own chain of coins. -/
namespace Talmud.HeavenlyVoiceAndThePeruta
open Catalog

def paragraph22 : List String := ["כְּהָדָא", "דְתַנִּי.", "כָּל", "הָרוֹצֶה", "לְהַחֲמִיר", "עַל", "עַצְמוֹ", "וְלִנְהוֹג", "כְּחוּמְרֵי", "בֵית", "שַׁמַּי", "וּכְחוּמְרֵי", "בֵית", "הִלֵּל", "עַל", "זֶה", "נֶאֱמַר", "וְהַכְּסִיל", "בַּחוֹשֶׁךְ", "הוֹלֵךְ.", "כְּקוּלֵּי", "אֵילּוּ", "וּכְקוּלֵּי", "אֵילּוּ", "נִקְרָא", "רָשָׁע.", "אֶלָּא", "אוֹ", "כְדִבְרֵי", "בֵית", "שַׁמַּי", "כְקוּלֵּיהֶם", "וּכְחוּמְרֵיהֶן.", "אוֹ", "כְדִבְרֵי", "בֵית", "הִלֵּל", "כְקוּלֵּיהֶן", "וּכְחוּמְרֵיהֶן.", "הָדָא", "דְתֵימַר", "עַד", "שֶׁלֹּא", "יָצָאת", "בַּת", "קוֹל.", "מִשֶׁיָּצָאת", "בַּת", "קוֹל", "לְעוֹלָם", "הֲלָכָה", "כְדִבְרֵי", "בֵית", "הִלֵּל.", "וְכָל", "הָעוֹבֵר", "עַל", "דִּבְרֵי", "בֵית", "הִלֵּל", "חַיָיב", "מִיתָה.", "תַּנֵּי", "יָצְתָה", "בַּת", "קוֹל", "וְאָמְרָה.", "אֵילּוּ", "וְאֵילּוּ", "דִבְרֵי", "אֱלֹהִים", "הֵן.", "אֲבָל", "הֲלָכָה", "כְדִבְרֵי", "בֵית", "הִלֵּל.", "אֵיכָן", "יָצָאת", "בַּת", "קוֹל.", "רִבִּי", "בֵּיבַי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "בְּיַבְנֶה", "יָצָאת", "בַּת", "קוֹל."]
def paragraph23 : List String := ["וְכַמָּה", "הִיא", "פְרוּטָה.", "אֶחָד", "מִשְּׁמוֹנֶה", "בְּאִסָּר", "הָאִיטַלְקִי.", "תַּנֵּי.", "הָאִיסָּר", "אֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה", "בְּדֵינָר", "כֶּסֶף.", "דֵּינָר", "כֶּסֶף", "אֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה", "לְדֵינָר", "זָהָב.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "סִילְעָא", "אַרְבָּעָה", "דֵינָרִין.", "שֵׁשׁ", "מָעָה", "כֶסֶף", "דֵּינָר.", "שְׁנֵי", "פּוּנְדְיוֹנִין", "מָעָה.", "מָעָה", "שְׁנֵי", "אִיסָּרִין.", "פּוּנדְיוֹן", "שְׁנֵי", "מסֵומִיסִּין.", "אִיסָּר", "שְׁנֵי", "קָרְדּיונְטֵס.", "מסִומִס", "שְׁנֵי", "פְרוּטוֹת.", "קָרְדּיונְטֵס", "סָלְקִין", "אֶחָד", "מִשְּׁלֹשִׁים", "וּשְׁנַיִם", "לְמַעֲלָה."]

def words : List String := paragraph22 ++ paragraph23
abbrev followsHillel (voiceWentOut choseHillel : Bool) := voiceWentOut || choseHillel
abbrev perutotPerDinar (perIssar issarPerDinar : Nat) := perIssar * issarPerDinar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 84).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-chiyya» then decide ((words.drop 112).take 2 = ["רִבִּי", "חִיָיה."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 46).take 8 = ["מִשֶׁיָּצָאת", "בַּת", "קוֹל", "לְעוֹלָם", "הֲלָכָה", "כְדִבְרֵי", "בֵית", "הִלֵּל."]) ∧
    (followsHillel true c = true ∧ (followsHillel false c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 93).take 4 = ["אֶחָד", "מִשְּׁמוֹנֶה", "בְּאִסָּר", "הָאִיטַלְקִי."] ∧
     (words.drop 98).take 6 = ["הָאִיסָּר", "אֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה", "בְּדֵינָר", "כֶּסֶף."]) ∧
    (perutotPerDinar 8 24 = 192) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeavenlyVoiceAndThePeruta
