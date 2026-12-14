import VerifiedTalmud.Catalog
/-! 6:1:15. A true argument selects Rabbi Yehuda, who places it in a case outside; the other view is Rabbi Meir’s. Count the white fire and the black fire as one each. -/
namespace Talmud.WhereTheScrollLay
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "תַנְחוּמָא.", "אִיתְקַשְׁיָית", "קוֹמֵי", "רִבִּי", "פִינְחָס.", "אַתְיָא", "כְרִבִּי", "יוּדָה", "וְלָא", "אַתְיָא", "כְרִבִּי", "מֵאִיר.", "מַה", "טַעֲמֵיהּ", "דְּרִבִּי", "יוּדָה.", "לָקוֹחַ", "אֵת", "סֵפֶר", "הַתּוֹרָה", "הַזֹּאת", "וְשַׂמְתֶּם", "אוֹתוֹ", "מִצַּד", "אֲרוֹן", "בְּרִית", "יְי", "וגו׳.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוּדָה", "דוּ", "אָמַר.", "אֵיכָן", "הָיָה", "סֵפֶר", "תּוֹרָה", "נָתוּן.", "כְּמִין", "גְּלוֹסֳּקוֹס", "עָשָׂה", "לוֹ", "מִבַּחוּץ", "וְהָיָה", "סֵפֶר", "תּוֹרָה", "נָתוּן", "לְתוֹכוֹ.", "מַה", "טַעֲמֵיהּ", "דְּרִבִּי", "מֵאִיר.", "וְנָתַתָּה", "אֶת", "הַכַּפּוֹרֶת", "עַל", "הָאָרוֹן", "מִלְמָעְלָה", "וגו׳.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "מֵאִיר", "דוּ", "אָמַר.", "אֵין", "מוּקְדָּם", "וּמְאוּחַר", "בַּתּוֹרָה.", "אֶלָּא", "וְאֶל", "הָאָרוֹן", "תִּתֵּן", "אֵת", "הָעֵדוּת", "אֲשֶׁר", "אֶתֵּן", "אֵלֶיךָ.", "וְאַחַר", "כָּךְ", "וְנָתַתָּה", "אֶת", "הַכַּפֹּרֶת", "עַל", "הָאָרוֹן", "מִלְמָעְלָה.", "רִבִּי", "פִינְחָס", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "הַתּוֹרָה", "שֶׁנָּתַן", "לוֹ", "הַקָּדוֹשׁ", "בָּרוךְ", "הוּא", "לְמֹשֶׁה", "נְתָנָהּ", "לוֹ", "אֵשׁ", "לְבָנָה", "חָרוּתָה", "בְאֵשׁ", "שְׁחוֹרָה.", "הִיא", "אֵשׁ", "מוּבְלֶלֶת", "בְאֵשׁ", "חֲצוּבָה", "מֵאֵשׁ", "וּנְתוּנָה", "מֵאֵשׁ.", "הָדָא", "הוּא", "דִכְתִיב", "מִימִינוֹ", "אֵשְׁ", "דָּת", "לָמוֹ."]

abbrev scrollInsideArk (yehuda : Bool) := !yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanhuma-b-abba» then decide ((words.drop 1).take 2 = ["רִבִּי", "תַנְחוּמָא."]) else
  if p = «rabbi-pinchas» then decide ((words.drop 89).take 3 = ["רִבִּי", "פִינְחָס", "בְשֵׁם"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["כְרִבִּי", "יוּדָה"]) else
  if p = «rabbi-meir» then decide ((words.drop 53).take 2 = ["דְּרִבִּי", "מֵאִיר."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 93).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «moses» then decide ((words.drop 102).take 1 = ["לְמֹשֶׁה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tanhuma-b-abba» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «moses» = true ∧
     (words.drop 41).take 5 = ["כְּמִין", "גְּלוֹסֳּקוֹס", "עָשָׂה", "לוֹ", "מִבַּחוּץ"]) ∧
    (scrollInsideArk true = false ∧ scrollInsideArk false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w b : Nat) :
    (inPassage «rabbi-tanhuma-b-abba» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «moses» = true ∧
     (words.drop 105).take 5 = ["אֵשׁ", "לְבָנָה", "חָרוּתָה", "בְאֵשׁ", "שְׁחוֹרָה."]) ∧
    (w = 1 → b = 1 → w + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WhereTheScrollLay
