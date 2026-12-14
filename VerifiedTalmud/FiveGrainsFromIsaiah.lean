import VerifiedTalmud.Catalog
/-! 1:1:9–11. Count wheat, shora, barley, nisman and spelt once each. Wheat is fit for the other offerings; barley alone supplies the offering of the suspected wife; spelt, oats and rye have neither. -/
namespace Talmud.FiveGrainsFromIsaiah
open Catalog

def paragraph9 : List String := ["רִבִּי", "שְׁמוּאֵל", "בֵּר", "נַחְמָן", "שָׁמַע", "כּוּלְּהֹן", "מִן", "אָהֵן", "קְרָיָיא", "וְשָׂם", "חִיטָּה", "שׂוֹרָה", "וּשְׂעוֹרָה", "נִסְמָן", "וְכֻוסֶּמֶת", "גְּבוּלָתוֹ.", "וְשָׂם", "חִיטָּה", "אֵילּוּ", "הַחִטִּים.", "שׂוֹרָה", "זוֹ", "שִׁיבּוֹלֶת", "שׁוּעַל", "וְלָמָּה", "נִקְרָא", "שְׁמָהּ", "שׂוֹרָה", "שֶׁהִיא", "עֲשׂוּיָה", "כְּשׁוּרָה.", "שְׂעוֹרָה", "אֵילּוּ", "הַשְּׁעוֹרִים.", "נִסְמָן", "זֶה", "הַשִּׁיפוֹן.", "וְכֻוסֶּמֶת", "זֶה", "הַכּוּסְמִין.", "גְּבוּלָתוֹ", "לֶחֶם.", "עַד", "כָּאן", "גְּבוּלוֹ", "שֶׁלְלֶחֶם.", "וּלְמֵידִין", "מִן", "הַקַּבָּלָה.", "אָמַר", "רִבִּי", "סִימוֹן", "מִן", "מָה", "דִכְתִיב", "וְיִסְּרוֹ", "לַמִּשְׁפָּט", "אֱלֹהָיו", "יוֹרֶינּוּ.", "כְּמִי", "שֶׁהוּא", "דְּבַר", "תּוֹרָה."]
def paragraph10 : List String := ["אָמַר", "רִבִּי", "סִימוֹן", "אִילֵּין", "נְשַׁיָיא", "דְאָמְרָן", "לָא", "נֵיעוֹל", "בְּנֵינָן", "לִכְנִישְׁתָּא", "אִין", "חֲמִי", "לֵיהּ", "מֵילַף", "מֵילַף", "הוּא.", "לָא", "עָבְדִין", "טַבָּאוּת", "אֶלָּא", "וְיִסְּרוֹ", "לַמִּשְׁפָּט", "אֱלֹהָיו", "יוֹרֶינּוּ."]
def paragraph11 : List String := ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "בְשֵׁם", "רִבִּי", "יוֹנָתָן", "דְּרִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָא", "הִיא.", "דְּתַנֵּי", "רִבִּי", "יוֹחָנָן.", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָא", "אוֹמֵר", "יָכוֹל", "תָּבִיא", "מִן", "הַכּוּסְמִין", "וְשִׁיבּוֹלֶת", "שׁוּעַל", "וְהַשִּׁיפוֹן.", "וְדִין", "הוּא", "וּמָה", "אִם", "הַחִיטִּים", "שֶׁכָּשְׁרוּ", "לִשְׁאָר", "כָּל", "הַמְּנָחוֹת", "לֹא", "כָשְׁרוּ", "לְמִנְחַת", "הָעוֹמֶר.", "כּוּסְמִין", "וְשִׁיבּוֹלֶת", "שׁוּעַל", "וְהַשִּׁיפוֹן", "שֶׁלֹּא", "כָשְׁרוּ", "לִשְׁאָר", "כָּל", "הַמְּנָחוֹת", "אֵינוֹ", "דִין", "שֶׁלֹּא", "יִכָּשְׁרוּ", "לְמִנְחַת", "הָעוֹמֶר.", "הַשְּׂעוֹרִין", "יוֹכִיחוּ", "שֶׁלֹּא", "כָשְׁרוּ", "לִשְׁאָר", "כָּל", "הַמְּנָחוֹת", "וְכָשְׁרוּ", "לְמִנְחַת", "הָעוֹמֶר.", "לֹא", "אִם", "אָמַרְתָּ", "בִּשְׂעוֹרִין", "שֶׁמִּנְחַת", "סוֹטָה", "בָאָה", "מֵהֶן.", "תֹּאמַר", "בְּכוּסְמִין", "וְשִׁיבּוֹלֶת", "שׁוּעַל", "וְשִׁיפוֹן", "שֶׁאֵין", "מִנְחַת", "סוֹטָה", "בָאָה", "מֵהֶן.", "יָצְאוּ", "הַחִטִּים", "מִן", "הַכָּתוּב", "וְכוּסְמִין", "וְשִׁיבּוֹלֶת", "שׁוּעַל", "וְהַשִּׁיפוֹן", "מִקַּל", "וְחוֹמֶר."]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev fitForOmer (fitForOtherOfferings sotahOfferingFromIt : Bool) := !fitForOtherOfferings && sotahOfferingFromIt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 0).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בֵּר", "נַחְמָן"]) else
  if p = «rabbi-simon» then decide ((words.drop 50).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 87).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 92).take 2 = ["רִבִּי", "יוֹנָתָן"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 95).take 7 = ["יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָא"]) else
  false

theorem textualCase (w s b n k : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 9).take 7 = ["וְשָׂם", "חִיטָּה", "שׂוֹרָה", "וּשְׂעוֹרָה", "נִסְמָן", "וְכֻוסֶּמֶת", "גְּבוּלָתוֹ."]) ∧
    (w = 1 → s = 1 → b = 1 → n = 1 → k = 1 → w + s + b + n + k = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 149).take 10 = ["הַשְּׂעוֹרִין", "יוֹכִיחוּ", "שֶׁלֹּא", "כָשְׁרוּ", "לִשְׁאָר", "כָּל", "הַמְּנָחוֹת", "וְכָשְׁרוּ", "לְמִנְחַת", "הָעוֹמֶר."]) ∧
    (fitForOmer true false = false ∧ fitForOmer false true = true ∧ fitForOmer false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveGrainsFromIsaiah
