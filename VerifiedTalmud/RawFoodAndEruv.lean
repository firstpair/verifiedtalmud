import VerifiedTalmud.Catalog
/-! 1:4:7. Rav’s positive rule is modeled only for food edible raw. Usable records eligibility by this route given independent conditions. No converse about other foods is assumed. Hold edibility raw fixed and compare independent fitness for an eruv. -/
namespace Talmud.RawFoodAndEruv
open Catalog

def words : List String := ["אָמְרוּן", "קוֹמֵי", "רִבִּי", "חִיָיה", "רוֹבָא.", "תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי", "כֵן.", "אוֹכֶל", "תִּשְׁבְּרוּ", "מֵאִתָּם", "בַּכֶּסֶף", "וַאֲכַלְתֶּם", "וְגַם", "מַיִם", "תִּכְרוּ", "מֵאִתָּם", "וגו׳.", "מַה", "מַיִם", "שֶׁלֹּא", "נִשְׁתַּנּוּ", "מִבְּרִיָיתָן", "אַף", "כָּל", "דָּבָר", "שֶׁלֹּא", "נִשְׁתַּנֶּה", "מִבְּרִיָיתוֹ.", "הָתִיבוּן.", "הֲרֵי", "מוּטַלְיָיה", "וּפַנְקְרֵיסִים", "וְקוּבָטִיּוֹת", "וּקְלָיוֹת", "וְחַמִּין", "שֶׁלָּהֶן", "הֲרֵי", "אֵילּוּ", "מוּתָּרִין.", "נִיחָא", "כוּלְּהֹן", "שֶׁהֵן", "יְכוֹלִין", "לְהִשָּׁרוֹת", "וְלַהחֳזֹר", "כְּמוֹ", "שֶׁהָיוּ.", "קְלָיוֹת", "מַה.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רַב.", "כָּל", "אוֹכֶל", "שֶׁהוּא", "נֶאֱכָל", "חַי", "כְּמוֹת", "שֶׁהוּא", "אֵין", "בּוֹ", "מִשּׁוּם", "תַּבְשִׁילֵי", "גוֹיִם", "וְיוֹצְאִין", "בּוֹ", "מִשּׁוּם", "עֵירוּבֵי", "תַבְשִׁילִין.", "מַה", "מְקַיֵים", "רִבִּי", "חִיָיא", "רוֹבָא", "אוֹכֶל", "תִּשְׁבְּרוּ", "מֵאִתָּם.", "בָּאוֹכֶל", "תְּשַׁבְּרוּ.", "הֶאֱכָלָתוֹ", "שִׁבַּרְתּוֹ.", "שֶׁאִם", "הָיָה", "קָשֶׁה", "עָלֶיךָ", "כְּאוֹכֶל", "תְּשַׁבְּרוֹ.", "וְאִם", "לָאו.", "הַכְרֶעַ", "עָלָיו", "כֶּסֶף.", "אָמְרִין.", "כֵּן", "הֲוָה", "רִבִּי", "יוֹנָתָן", "עֲבַד.", "כַּד", "הֲוָה", "חֲמִי", "בַּר", "נַשׁ", "רַב", "עֲלִיל", "לָקַרְתֵּיהּ", "הֲוָה", "מְשַׁלַּח", "לֵיהּ", "אִיקְרִין.", "מַיי", "אֲמַר.", "דְּאִין", "הֲוָה", "דַיֵין", "דְּיָיתֹם", "אוֹ", "דַיֵין", "דְּאַרְמְלָה", "נִישְׁכַּח", "אַפִּין", "מְפַיְיסֵיהּ", "עֲלוֹי."]

abbrev exceptionApplies (p : Person) (raw : Bool) := decide (p = «rav») && raw
abbrev usable (p : Person) (raw otherwiseFit : Bool) := exceptionApplies p raw && otherwiseFit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 1 = ["חִיָיה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 1 = ["שִׁמְעוֹן"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 55).take 1 = ["יוֹסֵי"]) else
  if p = «rav» then decide ((words.drop 59).take 1 = ["רַב."]) else
  if p = «rabbi-yonatan» then decide ((words.drop 104).take 1 = ["יוֹנָתָן"]) else
  false

theorem textualCase (raw fit : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 60).take 12 = ["כָּל", "אוֹכֶל", "שֶׁהוּא", "נֶאֱכָל", "חַי", "כְּמוֹת", "שֶׁהוּא", "אֵין", "בּוֹ", "מִשּׁוּם", "תַּבְשִׁילֵי", "גוֹיִם"] ∧
     (words.drop 72).take 5 = ["וְיוֹצְאִין", "בּוֹ", "מִשּׁוּם", "עֵירוּבֵי", "תַבְשִׁילִין."]) ∧
    (exceptionApplies «rav» raw ≠ usable «rav» raw fit ↔ raw = true ∧ fit = false) := by
  refine ⟨by decide, ?_⟩
  cases raw <;> cases fit <;> decide

theorem consequence (raw a b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 53).take 7 = ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רַב."]) ∧
    (usable «rav» raw a ≠ usable «rav» raw b ↔ raw = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases raw <;> cases a <;> cases b <;> decide

end Talmud.RawFoodAndEruv
