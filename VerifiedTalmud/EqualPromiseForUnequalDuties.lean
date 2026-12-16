import VerifiedTalmud.Catalog
/-! 1:1:31. Abba bar Kahana contrasts sending away the mother bird with honoring parents. Aḥa’s transmissions frame the comparison. Abun and Levi debate the weight of repayment. Both carry the promise of lengthened days. Shimon ben Yoḥai takes this equality as the premise for his parallel about punishment. -/
namespace Talmud.EqualPromiseForUnequalDuties
open Catalog

def words : List String := ["רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "אַבָּא", "בַּר", "כֲּהָנָא", "כְּתִיב", "אוֹרַח", "חַיִּים", "פֶּן", "תְּפַלֵּס", "נָעוּ", "מַעְגְּלוֹתֶיהָ", "וְלֹא", "תֵדָע.", "טִילְטֵל", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "מַתַּן", "שְׂכָרָן", "שֶׁל", "עוֹשֵׂי", "מִצְוֹת", "כְּדֵי", "שֶׁיְּהוּ", "עוֹשִׂין", "אוֹתָן", "בֶּאֱמוּנָה.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "יִצְחָק", "כְּתִיב", "מִכָּל", "מִשְׁמָר", "נְצוֹר", "לִבֶּךָ", "כִּי", "מִמֶּנּוּ", "תוֹצְאוֹת", "חַיִּים.", "מִכָּל", "מַה", "שֶׁאָמְרוּ", "לָךְ", "בַּתּוֹרָה", "הִשָּׁמֵר", "שֶׁאֵין", "אַתְּ", "יוֹדֵעַ", "מֵאֵי", "זֶה", "מֵהֶן", "יוֹצֵא", "לְךָ", "חַיִּים.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "כֲּהָנָא", "הִשְׁוָה", "הַכָּתוּב", "מִצְוָה", "קַלָּה", "שֶׁבְּקַלּוֹת", "לְמִצְוָה", "חֲמוּרָה", "שֶׁבַּחֲמוּרוֹת.", "מִצְוָה", "קַלָּה", "שֶׁבְּקַלּוֹת", "זֶה", "שִׁילּוּחַ", "הַקַּן.", "וּמִצְוָה", "חֲמוּרָה", "שֶׁבַּחֲמוּרוֹת", "זֶה", "כִּיבּוּד", "אָב", "וְאֵם.", "וּבִשְׁתֵּיהֶן", "כְּתִיב", "וְהַאֲרַכְתָּ", "יָמִים.", "אָמַר", "רִבִּי", "אָבוּן", "וּמָה", "אִם", "דָּבָר", "שֶׁהוּא", "פְרִיעַת", "הַחוֹב", "כְּתִיב", "בּוֹ", "לְמַעַן", "יִיטַב", "לָךְ", "וּלְמַעַן", "יַאֲרִיכוּן", "יָמֶיךְ.", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "חִסָּרוֹן", "כִּיס", "וְסִיכּוּן", "נְפָשׁוֹת", "לֹא", "כָּל", "שֶׁכֵּן.", "אָמַר", "רִבִּי", "לֵוִי", "וְהוּא", "דְּרַבָּה", "מִנָהּ", "גָּדוֹל", "הוּא", "דָּבָר", "שֶׁהוּא", "בִּפְרִיעַת", "חוֹב", "מִדָּבָר", "שֶׁאֵינוֹ", "בִּפְרִיעַת", "חוֹב.", "תַּנִּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחָי", "כְּשֵׁם", "שֶׁמַּתַּן", "שְׂכָרָן", "שָׁוֶה", "כָּךְ", "פּוּרְעָנוּתָן", "שָׁוֶה.", "מַה", "טַעַם", "עַיִן", "תִּלְעַג", "לְאָב", "וְתָבוּז", "לִקֲּהַת", "אֵם.", "עַיִן", "שֶׁהִלְעִיגָה", "עַל", "כִּיבּוּד", "אָב", "וְאֵם", "וּבִיזָּת", "עַל", "לֹא", "תִקַּח", "הָאֵם", "עַל", "הַבָּנִים", "יִקְּרָוּהָ", "עוֹרְבֵי", "נַחַל", "יָבוֹא", "עוֹרֵב", "שֶׁהוּא", "אַכְזָרִי", "וְיִקְּרֶנָּה", "וְאַל", "יֶהֱנֶה", "מִמֶּנָּה.", "וְיֹאכְלוּהָ", "בְּנֵי", "נֶשֶׁר.", "יָבוֹא", "נֶשֶׁר", "שֶׁהוּא", "רַחֲמָן", "וְיֹאכְלֶנָּה", "וְיֶהֱנֶה", "מִמֶּנָּה."]

abbrev comparison105 (parents : Bool) := if parents then ("heavy","long life") else ("light","long life")

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 0).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 3).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "כֲּהָנָא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 33).take 2 = ["רִבִּי", "יִצְחָק"]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 90).take 2 = ["רִבִּי", "אָבוּן"]) else
  if p = «rabbi-levi» then decide ((words.drop 117).take 2 = ["רִבִּי", "לֵוִי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 133).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחָי"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 72).take 6 = ["מִצְוָה", "קַלָּה", "שֶׁבְּקַלּוֹת", "זֶה", "שִׁילּוּחַ", "הַקַּן."] ∧
     (words.drop 78).take 7 = ["וּמִצְוָה", "חֲמוּרָה", "שֶׁבַּחֲמוּרוֹת", "זֶה", "כִּיבּוּד", "אָב", "וְאֵם."]) ∧
    ((comparison105 true).1 ≠ (comparison105 false).1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 85).take 4 = ["וּבִשְׁתֵּיהֶן", "כְּתִיב", "וְהַאֲרַכְתָּ", "יָמִים."] ∧
     (words.drop 137).take 7 = ["כְּשֵׁם", "שֶׁמַּתַּן", "שְׂכָרָן", "שָׁוֶה", "כָּךְ", "פּוּרְעָנוּתָן", "שָׁוֶה."]) ∧
    ((comparison105 p).2 = (comparison105 (!p)).2) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.EqualPromiseForUnequalDuties
