import VerifiedTalmud.Catalog
/-! 9:2:20–21. Code a washed surface as one, a soaked jar stopper as two, and any amount as three. Rabbi Ḥiyya, taken as bar Abba, reports Rabbi Yoḥanan; Rabbi Yannai bar Yishmael reports Rabbi Shimon ben Lakish; Rav Yehuda reports Shmuel. All agree on the measure at the start. A thousand thousands and a myriad of myriads, owed for every single drop. -/
namespace Talmud.RainEnoughForABlessing
open Catalog

def paragraph20 : List String := ["וְכַמָּה", "גְשָׁמִים", "יֵרְדוּ", "וִיהֵא", "אָדָם", "צָרִיךְ", "לְבָרֵךְ.", "רִבִּי", "חִיָיא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "בִּתְחִילָּה", "כְדֵי", "רְבִיעָה.", "וּבַסּוֹף", "כְּדֵי", "שֶּׁיּוּדְחוּ", "פָנֶיהָ.", "רִבִּי", "יַנַּאי", "בַּר", "יִשְׁמָעֵאל", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בִּתְחִילָּה", "כְדֵי", "רְבִיעָה.", "וּלְבַסּוֹף", "כְּדֵי", "שֶּׁתִּשְׁרֶה", "הַמְּגוּפָה.", "וְיֵשׁ", "מְגּוּפָה", "נִשְׁרֵית.", "אֶלָּא", "רוֹאִין", "אוֹתָהּ", "כְּאִילּוּ", "הִיא", "שְׁרוּיָה.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רַב", "יְהוּדָה", "וְרִבִּי", "יוֹנָה", "וְרַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל", "בִּתְחִילָּה", "כְדֵי", "רְבִיעָה.", "וּלְבַסּוֹף", "אֲפִילוּ", "כָּל", "שֶׁהוּא.", "רִבִּי", "יוֹסָה", "בְשֵׁם", "רִבִּי", "זְעִירָא", "לְהַפְסִיק", "תַּעֲנִית", "נֶאֱמְרָה.", "רִבִּי", "חִזְקִיָּה", "וְרִבִּי", "נָחוּם", "וְרַב", "אָדָא", "[בַּר", "אֲבִימִי]", "הֲווּן", "יָתְבִין.", "אָמַר", "רִבִּי", "[נָחוּם]", "לְרַב", "אָדָא", "בַּר", "אֲבִימִי", "לֹא", "מִסְתַּבְּרָא", "לִבְרָכָה", "נֶאֱמְרָה.", "אָמַר", "לֵיהּ", "הִין.", "אָמַר", "רִבִּי", "חִזְקִיָּה", "לְרַב", "אָדָא", "בַּר", "אֲבִימִי", "לֹא", "מִסְתַּבְּרָא", "לְהַפְסִיק", "תַּעֲנִית", "נֶאֱמְרָה.", "אָמַר", "לֵיהּ", "אִין.", "אָמַר", "לֵיהּ", "לָמָּה", "אָמַרְתָּ", "לֵיהּ", "הִין", "הָכִין.", "אָמַר", "לֵיהּ", "בְּשִׁיטַּת", "רִבִּי.", "אָמַר", "רִבִּי", "מָנָא", "לְרִבִּי", "חִזְקִיָּה", "מָנִי", "רַבֵּיהּ.", "אָמַר", "לֵיהּ", "רִבִּי", "זְעִירָא.", "אָמַר", "לֵיהּ", "וַאֲנָן", "אָמְרִינָן", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "זְעִירָא", "לְהַפְסִק", "תַּעֲנִית", "נֶאֱמְרָה."]
def paragraph21 : List String := ["רַב", "יְהוּדָה", "בַּר", "יְחֶזְקְאֵל", "אָמַר", "אַבָּא", "מְבָרֵךְ", "עַל", "יְרִידַת", "גְּשָׁמִים", "יִתְגַּדַּל", "וְיִתְקַדַּשׁ", "וְיִתְבָּרַךְ", "וְיִתְרוֹמַם", "שִׁמְךָ", "מַלְכֵּינוּ", "עַל", "כָּל", "טִיפָּה", "וְטִיפָּה", "שֶׁאַתְּ", "מוֹרִיד", "לָנוּ", "שֶׁאַתְּ", "מַמְנִיעָן", "זוּ", "מִזּוּ.", "כִּי", "יְגָרַע", "נִטְפֵי", "מָיִם.", "כְּמַה", "דְאַתְּ", "אָמַר", "וְנִגְרַע", "מֵעֶרְכֶּךָ.", "אָמַר", "רִבִּי", "יוּדָן", "וְלֹא", "עוֹד", "אֶלָּא", "שֶׁהוּא", "מוֹרִידָן", "בְּמִידָּה.", "שֶׁנֶּאֱמַר", "וּמַיִם", "תִּיכֵּן", "בְּמִידָּה.", "רִבִּי", "יוֹסֵי", "בַּר", "יַעֲקֹב", "סְלַק", "מְבַקְּרָה", "רִבִּי", "יוּדָן", "מִגְדָּלָיָא.", "עַד", "דַּהֲוָא", "תַּמָּן", "נָחַת", "מִיטְרָא", "וְשָׁמַע", "קָלֵיהּ", "אָמַר", "אֶלֶף", "אֲלָפִין", "וְרִיבֵּי", "רִיבְוָון", "חַיָיבִין", "לְהוֹדוֹת", "לִשְׁמָךְ", "מַלְכֵּינוּ", "עַל", "כָּל", "טִיפָּה", "וְטִיפָּה", "שֶׁאַתְּ", "מוֹרִיד", "לָנוּ", "שֶׁאַתְּ", "גּוֹמֵל", "טוֹבָה", "לַחַיָיבִים.", "אֲמַר", "לֵיהּ", "הֲדָא", "מְנָא", "לָךְ.", "אֲמַר", "לֵיהּ", "הָכִין", "הֲוָה", "רִבִּי", "סִימוֹן", "מְבָרֵךְ", "עַל", "יְרִידַת", "גְּשָׁמִים."]

def words : List String := paragraph20 ++ paragraph21
abbrev endMeasure (p : Person) : Nat := if p = «rabbi-yochanan-b-napacha» then 1 else if p = «rabbi-shimon-b-lakish» then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 7).take 3 = ["רִבִּי", "חִיָיא", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 3 = ["רִבִּי", "יוֹחָנָן", "בִּתְחִילָּה"]) else
  if p = «rabbi-yannai-b-yishmael» then decide ((words.drop 19).take 4 = ["רִבִּי", "יַנַּאי", "בַּר", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 24).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 51).take 3 = ["וְרַב", "יְהוּדָה", "בְשֵׁם"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 54).take 2 = ["שְׁמוּאֵל", "בִּתְחִילָּה"]) else
  if p = «rebbi-yose-b-jacob» then decide ((words.drop 192).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "יַעֲקֹב"]) else
  if p = «rabbi-simon» then decide ((words.drop 237).take 3 = ["רִבִּי", "סִימוֹן", "מְבָרֵךְ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai-b-yishmael» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rebbi-yose-b-jacob» = true ∧
     inPassage «rabbi-simon» = true ∧
     (words.drop 15).take 4 = ["וּבַסּוֹף", "כְּדֵי", "שֶּׁיּוּדְחוּ", "פָנֶיהָ."]) ∧
    (endMeasure «rabbi-yochanan-b-napacha» = 1 ∧ endMeasure «rabbi-shimon-b-lakish» = 2 ∧ endMeasure «shmuel-(amora)» = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai-b-yishmael» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rebbi-yose-b-jacob» = true ∧
     inPassage «rabbi-simon» = true ∧
     (words.drop 209).take 6 = ["אֶלֶף", "אֲלָפִין", "וְרִיבֵּי", "רִיבְוָון", "חַיָיבִין", "לְהוֹדוֹת"]) ∧
    (1000 * 1000 = 1000000 ∧ 10000 * 10000 = 100000000 ∧ 1000 * 1000 < 10000 * 10000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RainEnoughForABlessing
