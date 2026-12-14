import VerifiedTalmud.Catalog
/-! 1:9:11. Code the stitching as 0 and the knots of tefillin as 1. Rav Ḥananel reports the first in Rav’s name and Rabbi Yirmeya the second in the name of Rabbi Shmuel bar Rav Yitzḥak. The margins are stated in fingerbreadths. -/
namespace Talmud.TefillinKnotsFromSinai
open Catalog

def words : List String := ["רִבִּי", "זְעוּרָה", "רַב", "חֲנַנְאֵל", "בְּשֵׁם", "רַב.", "תִּיפוּרָהּ", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "קִשְׁרֵי", "תְפִיּלִּין", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי.", "רִבִּי", "יִרְמְיָה", "אַפְסָקַת", "רְצוּעֲתָה", "דִתְפִילָּתָה.", "שָׁאַל", "לְרִבִּי", "בָּא", "בַּר", "מָמָל.", "אָמַר", "לֵיהּ.", "וּקְשַׁרְתָּם.", "אֲפִילוּ", "קְשִׁירָה", "תַמָּה.", "רִבִּי", "זְעוּרָה", "אַפְסִיק", "גּוּדָא", "דִרְצוּעֲתָא.", "שָׁאַל", "לְרַב", "חוּנָה", "וּלְרַב", "קַטִּינָא", "וְשָׁרוּן", "לֵיהּ.", "אַפְסִיק", "זְמַן", "תִּינְיָינוּת", "וְשָׁרוּן", "לֵיהּ", "דְּלָא", "מִן", "אוּלְפָּן.", "רִבִּי", "בָּא", "בְּרֵיהּ", "דְּרִבִּי", "חִיָיה", "בַּר", "בָּא.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הֲלָכָה.", "זֶה", "שֶׁהוּא", "תוֹפֵר", "צָרִיךְ", "שֶׁיְּהֵא", "מְשַׁיֵיר", "מִלְּמַעֲלָן", "וּמִלְּמַטָּן", "כְּדֵי", "שְׁלֹּא", "יִקְרַע.", "וּמַחִי", "לֵיהּ", "עַל", "מוֹחָא.", "אִם", "הֲלָכָה", "לָמָּה", "לֹא", "יִקְרַע.", "וְאִם", "לֹא", "יִקְרַע", "לָמָּה", "הֲלָכָה.", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי", "שֶׁיְּהוּ", "כוֹתְבִין", "בְּעוֹרוֹת", "וְכוֹתְבִין", "בִּדְיוֹ", "וּמְסַרְגְּלִין", "בְקָנֶה", "וְכוֹרְכִין", "בְּשִׂיעֵר", "וְטוֹלִין", "בְּמַטְלִית", "וְדוֹבְקִין", "בַּדֶּבֶק", "וְתוֹפְרִין", "בְּגִידִין.", "וּכְשֶׁהוּא", "תוֹפֵר", "יְהֵא", "תוֹפֵר", "כְּתֶפֶר", "הַזֶּה.", "וְצָרִיךְ", "שֶׁיְּהֵא", "מְשַׁיֵיר", "בֵּין", "שִׁיטָּה", "לְשִׁיטָּה", "[כִ]מְלוֹא", "שִׁיטָּה.", "בֵּין", "תֵּיבָה", "לְתֵיבָה", "כִּמְלוֹא", "אוֹת.", "בֵּין", "אוֹת", "לְאוֹת", "כָּל", "שֶׁהוּא.", "בֵּין", "דַּף", "לְדַף", "מְלֹא", "גוֹדֶל.", "עָשָׂה", "סוֹף", "הַדַּף", "שָׁוֶה", "לִתְחִילָּתוֹ", "פָּסַל.", "צָרִיךְ", "לִיתֵּן", "רֵיוַח", "בַּסֵּפֶר", "מִלְּמַעֲלָן", "שְׁתֵּי", "אֶצְבָּעוֹת", "ומִלְּמַטָּן", "שָׁלוֹשׁ.", "רִבִּי", "אוֹמֵר.", "בַּתּוֹרָה", "מִלְּמַעֲלָן", "שָׁלֹשׁ", "ומִלְּמַטָּן", "טֶפַח.", "וְצָרִיךְ", "שֶׁיְּהֵא", "מְשַׁיֵיר", "בֵּין", "סֵפֶר", "לְסֵפֶר", "כִּמְלוֹא", "אַרבַּע", "שִׁיטִּין.", "וּבְנָבִיא", "שֶׁלְשְׁנֵים", "עָשָׂר", "שָׁלֹשׁ.", "וְצָרִיךְ", "שֶׁיְּהֵא", "גוֹמֵר", "בְּאֶמְצַע", "הַדַּף", "וּמַתְחִיל", "בְּאֶמְצָעִיתוֹ.", "וּבְנָבִיא", "גוֹמֵר", "בְּסוֹפוֹ", "וּמַתְחִיל", "בְּרֹאשׁוֹ.", "וּבְנָבִיא", "שֶׁלְשְׁנֵים", "עָשָׂר", "אָסוּר.", "אֵין", "עוֹשִׂין", "יְרִיעָה", "פְּחוּתָה", "מִשְּׁלֹשָׁה", "דַפִּין", "וְלֹא", "יוֹתֵר", "עַל", "שְׁמוֹנֶה.", "הָדָא", "דְאַתְּ", "אֲמַר.", "בַּתְּחִילָּה.", "אֲבָל", "בַּסּוֹף", "אֲפִילוּ", "כָּל", "שֶׁהוּא.", "וּבַקְּלָפִים", "לֹא", "נָתְנוּ", "חֲכָמִים", "שִׁיעוּר."]

abbrev report (p : Person) : Option Nat := if p = «rav-chananel» then some 0 else if p = «rabbi-yirmeyah» then some 1 else none

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זְעוּרָה"]) else
  if p = «rav-chananel» then decide ((words.drop 3).take 1 = ["חֲנַנְאֵל"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["בְּשֵׁם", "רַב."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 11).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 14).take 4 = ["שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 30).take 3 = ["בָּא", "בַּר", "מָמָל."]) else
  if p = «rav-huna» then decide ((words.drop 46).take 1 = ["חוּנָה"]) else
  if p = «rav-ketina» then decide ((words.drop 48).take 1 = ["קַטִּינָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 70).take 1 = ["יוֹחָנָן."]) else
  if p = «rabi» then decide ((words.drop 159).take 2 = ["רִבִּי", "אוֹמֵר."]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-ketina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 4 = ["תִּיפוּרָהּ", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי."] ∧
     (words.drop 18).take 5 = ["קִשְׁרֵי", "תְפִיּלִּין", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי."]) ∧
    (report «rav-chananel» = some 0 ∧ report «rabbi-yirmeyah» = some 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (top bottom : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-ketina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 154).take 5 = ["מִלְּמַעֲלָן", "שְׁתֵּי", "אֶצְבָּעוֹת", "ומִלְּמַטָּן", "שָׁלוֹשׁ."]) ∧
    (top = 2 → bottom = 3 → top < bottom ∧ top + bottom = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TefillinKnotsFromSinai
