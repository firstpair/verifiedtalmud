import VerifiedTalmud.Catalog
/-! 6:1:5. The ancestors inherited the land of seven nations and the future promise names ten. Count the Kenite, the Kenizzite and the Kadmonite once each and add them to the seven. -/
namespace Talmud.TenNationsToCome
open Catalog

def words : List String := ["מַה", "מְקַיֵים", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָא", "וּבְכָל", "זֹאת.", "מִכֵּיוָן", "שִׁקִּיבְּלוּ", "עֲלֵיהֶן", "בְּסֵבֶר", "פָּנִים", "יָפוֹת", "הֶעֱלָה", "עֲלֵיהֶן", "הַכָּתוּב", "כְּאִילּוּ", "מֵאֵילֵיהֶן", "קִיבְּלוּ", "עֲלֵיהֶן.", "מַה", "מְקַיֵים", "רִבִּי", "לָעְזָר", "מֵאֲבֹתֶיךָ.", "פָּתַר", "לָהּ", "לְעָתִיד", "לָבוֹא.", "דְּאָמַר", "רִבִּי", "חֶלְבּוֹ", "שִׁמְעוֹן", "בַּר", "בָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "אֲבוֹתֶיךָ", "יָרְשׁוּ", "אֶרֶץ", "שֶׁל", "שִׁבְעַת", "עַמְמִים.", "וְאַתֶּם", "עֲתִידִין", "לִירֵשׁ", "אֶרֶץ", "שֶׁל", "עֶשֶׂר", "עַמְמִים.", "תְּלָתֵי", "חוֹרַנִיָיתָא", "אִילֵּין", "אִינּוּן", "אֶת", "הַקֵּינִי", "וְאֶת", "הַקְּנִיזִי", "וְאֶת", "הַקַּדְמוֹנִי.", "רִבִּי", "יוּדָה", "אָמַר", "עֲרָבִיָּיא", "שַׁלְמַיָיא", "נַבָּטַיָיא.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "אַסִּיָּא", "וְאִסְפַּמִּיָּא", "וְדַמֶּשֶׂק.", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר", "אַסִּיָיא", "וְקַרְתִּיגֵנִי", "וְתוֹרְקִי.", "רִבִּי", "אוֹמֵר", "אֱדוֹם", "וּמוֹאַב", "וְרֵאשִׁית", "בְּנֵי", "עַמּוֹן.", "מֵאֲבוֹתֶיךָ.", "אֲבוֹתֶיךָ", "אַף", "עַל", "פִּי", "שֶׁנִּגְאֲלוּ", "חָזְרוּ", "וְנִשְׁתַּעְבְּדוּ.", "אֲבָל", "אַתֶּם", "מִשֶּׁאַתֶּם", "נִגְאָלִין", "עוֹד", "אֵין", "אַתֶּם", "מִשְׁתַּעְבְּדִין.", "מַה", "טַעַם", "שַׁאֲלוּ", "נָא", "וּרְאוּ", "אִם", "יוֹלֵד", "זָכָר.", "כְּשֵׁם", "שֶׁאֵין", "הַזָּכָר", "יוֹלֵד", "כָּךְ", "אַתֶּם", "מִשֶּׁאַתֶּם", "נִגְאָלִין", "עוֹד", "אֵין", "אַתֶּם", "מִשְׁתַּעְבְּדִין."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 3).take 3 = ["יוֹסֵי", "בַּר", "חֲנִינָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 23).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-helbo» then decide ((words.drop 32).take 1 = ["חֶלְבּוֹ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 62).take 3 = ["רִבִּי", "יוּדָה", "אָמַר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 68).take 3 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר"]) else
  if p = «rabi» then decide ((words.drop 82).take 3 = ["רִבִּי", "אוֹמֵר", "אֱדוֹם"]) else
  false

theorem textualCase (p f : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 39).take 6 = ["אֲבוֹתֶיךָ", "יָרְשׁוּ", "אֶרֶץ", "שֶׁל", "שִׁבְעַת", "עַמְמִים."] ∧
     (words.drop 45).take 7 = ["וְאַתֶּם", "עֲתִידִין", "לִירֵשׁ", "אֶרֶץ", "שֶׁל", "עֶשֶׂר", "עַמְמִים."]) ∧
    (p = 7 → f = 10 → f - p = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 56).take 6 = ["אֶת", "הַקֵּינִי", "וְאֶת", "הַקְּנִיזִי", "וְאֶת", "הַקַּדְמוֹנִי."]) ∧
    (a = 1 → b = 1 → c = 1 → 7 + (a + b + c) = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenNationsToCome
