import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:5:17–18. The number is the day of mourning; no other ground for washing is assumed. Day 3 stands for any day within the seven. The Rabbi Aḥa who gave the ruling and the Rabbi Yose of the second case are not identified here. -/
namespace Talmud.MournersWashingAllSeven
open Catalog

def paragraph17 : List String := ["תַּנֵּי.", "אֵילּוּ", "דְּבָרִים", "שֶׁאָבֵל", "אָסוּר", "בָּהֶן", "כָּל", "שִׁבְעָה.", "בִּרְחִיצָה", "בְסִיכָה", "בִנְעִילַת", "הַסַּנְדָּל", "וּבְתַשְׁמִישׁ", "הַמִּיטָּה", "מִלְּסַפֵּר", "וּמִלְכַבֵּס", "מִלִּקְרוֹת", "בַּתּוֹרָה", "ומִלְּשַׁנּוֹת", "מִדְרָשׁ", "הֲלָכוֹת", "וְהַגָּדוֹת", "מִשְּׁאֵילַת", "שָׁלוֹם", "וּמִלַּעֲשׂוֹת", "מְלָאכָה.", "מָאן", "תַּנָּא.", "אָבֵל", "אָסוּר", "בִּרְחִיצָה", "כָּל", "שִׁבְעָה.", "רִבִּי", "נָתָן.", "רִבִּי", "אִמִּי", "הֲוָה", "לֵיהּ", "עוֹבְדָא.", "שָׁאַל", "לְרִבִּי", "חִיָיה", "בַּר", "בָּא", "וְהוֹרֵי", "לֵיהּ", "כָּל", "שִׁבְעָה", "כְרִבִּי", "נָתָן.", "רִבִּי", "יוֹסֵה", "הֲוָה", "לֵיהּ", "עוֹבְדָא.", "שָׁלַח", "לְרִבִּי", "בָּא", "בַּר", "כֹּהֵן.", "אָמַר", "לֵיהּ.", "וְלֹא", "כֵן", "אַלְפָּן", "רִבִּי.", "רִבִּי", "אִמִּי", "הֲוָה", "לֵיהּ", "עוֹבְדָא.", "וְשָׁאַל", "לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "וְהוֹרֵי", "לֵיהּ", "כָּל", "שִׁבְעָה", "כְרִבִּי", "נָתָן.", "אָמַר", "לֵיהּ.", "וְדִילְמָא", "תְּרֵין", "עוֹבְדִין", "אִינּוּן.", "אֲנָן", "אָמְרִין", "לָהּ", "עַל", "דְּרִבִּי", "חִיָיה", "בַּר", "אַבָּא", "וְאַתּוֹן", "אָמְרִין", "לָהּ", "עַל", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "וְעוֹד", "מִן", "הָדָא.", "רִבִּי", "חָמָא", "אָבוֹי", "דְּרַב", "הוֹשַׁעְיָה", "הֲוָה", "לֵיהּ", "עוֹבְדָא.", "שְׁאִל", "לְרַבָּנִן", "וְאָסְרִין.", "רִבִּי", "יוֹסֵה", "בָעֵי.", "הֵיידָן", "רַבָּנִן.", "רַבָּנִן", "דְּהָכָא", "[אוֹ]", "רַבָּנִן", "מִדְּרוֹמָא.", "אִין", "תֵּימַר", "רַבָּנִן", "דְּהָכָא.", "נִיחָא.", "אִין", "תֵּימַר", "רַבָּנִן", "דִּדְרוֹמָא.", "רַבְרְבַיָיא", "קוֹמוֹי", "וְהוּא", "שְׁאִיל", "לִזְעִירַיָיא.", "אִין", "תֵּימַר", "רַבָּנִן", "דְּהָכָא.", "נִיחָא.", "אִין", "תֵּימַר", "רַבָּנִן", "דִּדְרוֹמָא.", "אַתּוֹן", "שָׁרְיָין", "וְאֵינּוּן", "אָסְרִין.", "דְּתַנֵּי.", "מְקוֹם", "שְׁנָּהֲגוּ", "לִרְחוֹץ", "אַחַר", "הַמִּיטָּה", "מַרְחִיצִין.", "וּבְדָרוֹם", "מַרְחִיצִין.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "מִי", "שֶׁהוּא", "מַתִּיר", "אֶת", "הָרְחִיצָה", "עוֹשֶׂה", "אוֹתָהּ", "כַּאֲכִילָה", "וּשְׁתִיָיה.", "הָדָא", "דְּאַתָּ", "מַר", "בִּרְחִיצָה", "שֶׁהִיא", "שֶׁלְתַּעֲנוֹג.", "אֲבָל", "בִּרְחִיצָה", "שֶׁאֵינָהּ", "שֶׁלְתַּעֲנוֹג", "מוּתָּר.", "שְׁמוּאֵל", "בַּר", "אַבָּא", "עָלוּ", "בוֹ", "חַטָּטִין.", "אֶתוֹן", "וּשְׁאָלוּן", "לְרִבִּי", "יָסָא.", "מָהוּ", "דְּיַסְחֵי.", "אֲמַר", "לוֹן.", "וְאִין", "לָא", "סְחִי", "מַיִית", "הוּא.", "אִין", "כֵּינִי", "אֲפִילוּ", "בְתִשְׁעָה", "בְאַב.", "אִין", "כֵּינִי", "אֲפִילוּ", "בְיוֹם", "הַכִּיפּוּרִים.", "רִבִּי", "יוֹסֶי", "בֶן", "חֲנִינָה", "רָאוּ", "אוֹתוֹ", "טוֹבֵל.", "אִין", "לְקֵירוּיָיו", "לָא", "יָדְעִין", "וְאִין", "לְהַקֵּר", "גּוּפוֹ", "שֶׁאֵין", "רְחִיצַת", "צוֹנִין", "רְחִיצָה", "לָא", "יָדְעִין.", "הוֹרֵי", "רִבִּי", "בָּא", "בַּר", "כֹּהֶן", "כָּהֵן", "תַּנָּיָיא."]
def paragraph18 : List String := ["הוֹרֵי", "רִבִּי", "אָחָא", "בַּבָּא", "מִן", "הַדֶּרֶךְ", "וְהָיוּ", "רַגְלָיו", "קֶיהוֹת", "עָלָיו", "שֶׁמּוּתָּר", "לְהַרְחִיצָם", "בַּמַּיִם.", "תַּנֵּי.", "אָבֵל", "וּמְנוּדֶּה", "שֶׁהָיוּ", "מְהַלְּכִין", "בַּדֶּרֶךְ", "מוּתָּרִין", "בִּנְעִילַת", "הַסַּנְדָּל.", "לִכְשֶׁיָּבוֹאוּ", "לָעִיר", "יַחֲלוֹצוּ.", "וְכֵן", "בְּתִשְׁעָה", "בְאַב", "וְכֵן", "בְּתַעֲנִית", "צִיבּוּר.", "תַּנֵּי.", "מְקוֹם", "שְׁנָּהֲגוּ", "לִשְׁאוֹל", "בְשָׁלוֹם", "אֲבֵילִים", "בַּשַּׁבָּת", "שׁוֹאֲלִין.", "וּבַדָּרוֹם", "שׁוֹאֲלִין.", "רִבִּי", "הוֹשַׁעְיָה", "רַבָּא", "אֲזַל", "לְחַד", "אֲתַר.", "חֲמָא", "אָבֵילַיָיא", "בְשׁוּבְתָא", "וּשְׁאַל", "בּוֹן.", "אֲמַר.", "אֲנִי", "אֵינִי", "יוֹדֵעַ", "מִנְהַג", "מְקוֹמְכֶם.", "אֶלָּא", "שָׁלוֹם", "עֶלֵיכֶם", "כְּמִנְהַג", "מְקוֹמֵינוּ.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲלַפְתָּא", "הֲוָה", "מְשַׁבֵּחַ", "בְּירִבִּי", "מֵאִיר", "קוֹמֵי", "צִיפּוֹרָאִיי.", "אָדָם", "גָּדוֹל", "אָדָם", "קָדוֹשׁ", "אָדָם", "צְנוּעַ.", "חַד", "זְמַן", "חֲמָא", "אָבֵילַיָיא", "בְּשַׁבְּתָא", "וּשְׁאַל", "בּוֹן.", "אָמְרִין", "לֵיהּ.", "רִבִּי.", "אָהֶנּוּ", "דְאַתְּ", "מַתְנִי", "שְׁבָחֵיהּ.", "אֲמַר", "לוֹן.", "מָה", "עֲבַד.", "אָמְרוּ", "לֵיהּ.", "חֲמָא", "אָבֵילַיָא", "בְשׁוּבְתָא", "וּשְׁאַל", "בּוֹן.", "אֲמַר", "לוֹן.", "בָּעֵיי", "אַתּוֹן", "מֵידַע", "מָהוּ", "חֵיילֵיהּ.", "בָּא", "לְהוֹדִיעֵנוּ", "שֶׁאֵין", "אֵבֶל", "בַּשַּׁבָּת.", "דִּכְתִיב", "בִּרְכַּת", "יי", "הִיא", "תַעֲשִׁיר.", "זוֹ", "בִּרְכַּת", "שַׁבָּת.", "וְלֹא", "יוֹסִיף", "עֶצֶב", "עִמָּהּ.", "זוֹ", "אֲבֵילוּת.", "כְּמַה", "דַתְּ", "אֲמַר", "נֶעֱצַב", "הַמֶּלֶךְ", "עַל", "בְּנוֹ."]

def words : List String := paragraph17 ++ paragraph18
abbrev mayWash (day : Nat) (feetAcheFromRoad : Bool) := decide (7 < day) || feetAcheFromRoad

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 33).take 2 = ["רִבִּי", "נָתָן."]) else
  if p = «rabbi-ammi» then decide ((words.drop 35).take 2 = ["רִבִּי", "אִמִּי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 41).take 4 = ["לְרִבִּי", "חִיָיה", "בַּר", "בָּא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 73).take 4 = ["לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rebbi-abba-b-cohen» then decide ((words.drop 57).take 4 = ["לְרִבִּי", "בָּא", "בַּר", "כֹּהֵן."]) else
  if p = «rabbi-oshaya» then decide ((words.drop 287).take 3 = ["רִבִּי", "הוֹשַׁעְיָה", "רַבָּא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 309).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲלַפְתָּא"]) else
  if p = «rabbi-meir» then decide ((words.drop 316).take 1 = ["מֵאִיר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((paragraph17.drop 51).take 3 = ["רִבִּי", "יוֹסֵה", "הֲוָה"]) else
  if p = «rebbi-hama-the-father-of-rebbi-hoshaia» then decide ((paragraph17.drop 108).take 5 = ["רִבִּי", "חָמָא", "אָבוֹי", "דְּרַב", "הוֹשַׁעְיָה"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((paragraph17.drop 166).take 4 = ["רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rav-shmuel-b-abba» then decide ((paragraph17.drop 190).take 3 = ["שְׁמוּאֵל", "בַּר", "אַבָּא"]) else
  if p = «rabbi-assi» then decide ((paragraph17.drop 198).take 2 = ["לְרִבִּי", "יָסָא."]) else
  if p = «rabbi-yose-b-chanina» then decide ((paragraph17.drop 219).take 4 = ["רִבִּי", "יוֹסֶי", "בֶן", "חֲנִינָה"]) else
  if p = «rav-aha» then decide ((paragraph18.drop 1).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «king-david» then decide ((paragraph18.drop 134).take 1 = ["הַמֶּלֶךְ"]) else
  if p = «absalom» then decide ((paragraph18.drop 135).take 2 = ["עַל", "בְּנוֹ."]) else
  false

theorem textualCase  :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-hama-the-father-of-rebbi-hoshaia» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav-shmuel-b-abba» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rav-aha» = true ∧
     participant «king-david» = true ∧
     participant «absalom» = true) ∧
    ((inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 28).take 5 = ["אָבֵל", "אָסוּר", "בִּרְחִיצָה", "כָּל", "שִׁבְעָה."]) ∧
    (mayWash 7 false = false ∧ mayWash 8 false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-hama-the-father-of-rebbi-hoshaia» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav-shmuel-b-abba» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rav-aha» = true ∧
     participant «king-david» = true ∧
     participant «absalom» = true) ∧
    ((inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 249).take 10 = ["בַּבָּא", "מִן", "הַדֶּרֶךְ", "וְהָיוּ", "רַגְלָיו", "קֶיהוֹת", "עָלָיו", "שֶׁמּוּתָּר", "לְהַרְחִיצָם", "בַּמַּיִם."]) ∧
    (mayWash 3 f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MournersWashingAllSeven
