import VerifiedTalmud.Catalog
/-! 7:5:1, 7:5:3–4. Assume the husband imposed the vow and there is no objection to the household visited. Rabbi Meir in Rabbi Akiva’s name explains reciprocity. Either a mourning or celebration restriction triggers divorce with payment. The visit restriction has an exception. Disclosure of private speech or the other humiliating condition suffices independently. The contrast between Er’s example and a pointless task concerns the reading of that condition. -/
namespace Talmud.LimitsOnSocialVows
open Catalog

def paragraph1 : List String := ["משנה:", "הַמַּדִּיר", "אֶת", "אִשְׁתּוֹ", "שֶׁלֹּא", "תֵלֵךְ", "לְבֵית", "הָאֵבֶל", "אוֹ", "לְבֵית", "הַמִּשְׁתֶּה", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה", "מִפְּנֵי", "שֶׁנוֹעֵל", "בְּפָנֶיהָ.", "וְאִם", "הָיָה", "טוֹעֵן", "מִשּׁוּם", "דָּבָר", "אַחֵר", "רַשַּׁאי.", "אִם", "אָמַר", "לָהּ", "שֶׁתֹּאמְרִי", "לִפְלוֹנִי", "מַה", "שֶׁאָמַרְתִּי", "לָךְ", "אוֹ", "שֶׁתִּהְיִי", "מְמַלְּאָה", "וּמְעָרָה", "לְאַשָּׁפוֹת", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה."]
def paragraph3 : List String := ["אִם", "הָיָה", "טוֹעֵן", "מִשּׁוּם", "דָּבָר", "אַחֵר", "רַשַּׁאי.", "מִשּׁוּם", "שֶׁם", "רַע."]
def paragraph4 : List String := ["אָמַר", "לָהּ", "עַל", "מְנָת", "שֶׁתֹּאמְרִי", "לְאִישׁ", "פְּלוֹנִי", "מַה", "שֶׁאָמַרְתְּ", "לִי.", "בְּיָחִיד.", "אוֹ", "שֶׁאָמַרְתִּי", "לָךְ.", "בְּיָחִיד.", "אוֹ", "שֶׁתְּהֵא", "מְמַלָּא", "וּמְעָרָה", "לְאַשָּׁפוֹת", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה.", "תַּמָּן", "אָמְרִין.", "כְּגוֹן", "מַעֲשֵׂה", "עֵר.", "וְרַבָּנִין", "דְּהָכָא", "אָמְרִין.", "דְּבָרִים", "שֶׁלְּבַטָּלָה."]

def words : List String := paragraph1 ++ paragraph3 ++ paragraph4
def context7s5p4 : List String := ["אָמַר", "לָהּ", "עַל", "מְנָת", "שֶׁתֹּאמְרִי", "לְאִישׁ", "פְּלוֹנִי", "מַה", "שֶׁאָמַרְתְּ", "לִי.", "בְּיָחִיד.", "אוֹ", "שֶׁאָמַרְתִּי", "לָךְ.", "בְּיָחִיד.", "אוֹ", "שֶׁתְּהֵא", "מְמַלָּא", "וּמְעָרָה", "לְאַשָּׁפוֹת", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה.", "תַּמָּן", "אָמְרִין.", "כְּגוֹן", "מַעֲשֵׂה", "עֵר.", "וְרַבָּנִין", "דְּהָכָא", "אָמְרִין.", "דְּבָרִים", "שֶׁלְּבַטָּלָה."]
def context7s5p2 : List String := ["הלכה:", "הַמַּדִּיר", "אֶת", "אִשְׁתּוֹ", "שֶׁלֹּא", "תֵלֵךְ", "לְבֵית", "הָאֵבֶל", "כול׳.", "הִדִּירָהּ", "שֶׁלֹּא", "לְהַשְׁאִיל", "נָפָה", "וּכְבָרָה.", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה.", "מִפְּנֵי", "שֶׁהוּא", "מַשִּׂיאָהּ", "שֶׁם", "רַע", "בִּשְׁכֵינוֹתֶיהָ.", "וְכֵן", "הִיא", "שֶׁנָּדְרָה", "שֶׁלֹּא", "לְהַשְׁאִיל", "נָפָה", "וּכְבָרָה", "תֵצֵא", "שֶׁלֹּא", "בִּכְתוּבָּה.", "מִפְּנֵי", "שֶׁהִיא", "מַשִּׂיאָתוֹ", "שֶׁם", "רַע", "עַל", "שְׁכֵינָיו.", "הִדִּירָהּ", "שֶׁלֹּא", "תֵלֵךְ", "לְבֵית", "הָאֵבֶל", "אוֹ", "לְבֵית", "הַמִּשְׁתֶּה", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה.", "שֶׁלְּמָחָר", "מֵתָהּ", "מוּטָּל", "לְפָנֶיהָ", "וְאֵין", "בִּרְיָיה", "מַשְׁגָּחַת", "עָלֶיהָ.", "וְכֵן", "הִיא", "שֶׁנָּדְרָה", "שֶׁלֹּא", "תֵלֵךְ", "לְבֵית", "הָאֵבֶל", "אוֹ", "לְבֵית", "הַמִּשְׁתֶּה", "תֵצֵא", "שֶׁלֹּא", "בִּכְתוּבָּה.", "שֶׁלְּמָחָר", "מֵתוֹ", "מוּטָּל", "לְפָנָיו", "וְאֵין", "בִּרְיָיה", "מַשְׁגָּחַת", "עָלָיו.", "רִבִּי", "מֵאִיר", "אוֹמֵר", "מִשּׁוּם", "רִבִּי", "עֲקִיבָה", "רַבּוֹ.", "טוֹב", "לָלֶכֶת", "אֶל", "בֵּית", "הָאֵבֶל", "מִלֶּכֶת", "אֶל", "בֵּית", "הַמִּשְׁתֶּה", "בַּאֲשֶׁר", "הוּא", "סוֹף", "כָּל", "הָאָדָם", "וְהַחַי", "יִתֵּן", "אֶל", "לִבּוֹ.", "מַה", "תַלְמוּד", "לוֹמַר", "וְהַחַי", "יִתֵּן", "אֶל", "לִבּוֹ.", "אֶלָּא", "עֲבַד", "דְּיַעַבְדּוֹן", "סְפוֹד", "דְּיִסְפְּדוּן", "קֲבוֹר", "דְּיִקְבְּרוּן", "לְוַויי", "דְּיִלְווּן."]
def divorce (visits barred disclosure task : Bool) := (visits && !barred) || disclosure || task
def task (eastern : Bool) := if eastern then 1 else 2
def inPassage (p : Person) : Bool :=
  if p = «er-(firstborn-son-of-judah)» then decide ((context7s5p4.drop 25).take 3 = ["כְּגוֹן", "מַעֲשֵׂה", "עֵר."]) else
  if p = «rabbi-meir» then decide ((context7s5p2.drop 80).take 3 = ["רִבִּי", "מֵאִיר", "אוֹמֵר"]) else
  if p = «rabbi-akiva» then decide ((context7s5p2.drop 83).take 4 = ["מִשּׁוּם", "רִבִּי", "עֲקִיבָה", "רַבּוֹ."]) else
  false

theorem isolation (mourning celebration : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 10 = ["שֶׁלֹּא", "תֵלֵךְ", "לְבֵית", "הָאֵבֶל", "אוֹ", "לְבֵית", "הַמִּשְׁתֶּה", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה"]) ∧
    (divorce (mourning || celebration) false false false = (mourning || celebration)) := by
  refine ⟨by decide, ?_⟩
  cases mourning <;> cases celebration <;> decide

theorem interpretations (privateSpeech job : Bool) :
    (inPassage «er-(firstborn-son-of-judah)» = true ∧
     (words.drop 47).take 3 = ["מִשּׁוּם", "שֶׁם", "רַע."] ∧
     (words.drop 75).take 3 = ["כְּגוֹן", "מַעֲשֵׂה", "עֵר."]) ∧
    (divorce true true privateSpeech job = (privateSpeech || job) ∧ task true ≠ task false) := by
  refine ⟨by decide, ?_⟩
  cases privateSpeech <;> cases job <;> decide

end Talmud.LimitsOnSocialVows
