import VerifiedTalmud.Catalog
/-! 8:1:1. Rabbi Haggai and Rabbi Hiyya bar Abba derive the holy tongue at 8:1:2, following Rabbi Akiva or Rabbi Yishmael. Any pair of tribes is excluded, including Judah against Benjamin. -/
namespace Talmud.HolyTongueForWar
open Catalog

def words : List String := ["משנה:", "מְשׁוּחַ", "מִלְחָמָה", "בְּשָׁעָה", "שֶׁהוּא", "מְדַבֵּר", "אֶל", "הָעָם", "בִּלְשׁוֹן", "הַקּוֹדֶשׁ", "הָיָה", "מְדַבֵּר", "שֶׁנֶּאֱמַר", "וְהָיָה", "כְּקָרָבְכֶם", "אֶל", "הַמִּלְחָמָה", "וְנִגַּשׁ", "הַכֹּהֵן", "זֶה", "כֹּהֵן", "מְשׁוּחַ", "מִלְחָמָה.", "וְדִבֵּר", "אֶל", "הָעָם", "בִּלְשׁוֹן", "הַקּוֹדֶשׁ.", "וְאָמַר", "אֲלֵיהֶם", "שְׁמַע", "יִשְׂרָאֵל", "אַתֶּם", "קְרֵיבִים", "הַיּוֹם", "לַמִּלְחָמָה", "עַל", "אוֹיְבֵיכֶם.", "עַל", "אוֹיְבֵיכֶם", "וְלֹא", "עַל", "אֲחֵיכֶם.", "לֹא", "יְהוּדָה", "עַל", "שִׁמְעוֹן", "וְלֹא", "שִׁמְעוֹן", "עַל", "בִּנְיָמִן", "שֶׁאִם", "תִּפְּלוּ", "בְיָדָם", "יְרַחֲמוּ", "עֲלֵיכֶם."]

def context8s1p2 : List String := ["הלכה:", "מְשׁוּחַ", "מִלְחָמָה", "כול׳.", "מְשׁוּחַ", "מִלְחָמָה", "לָמָּה.", "בְּגִין", "דִּכְתִיב", "וְדִיבֵּר.", "הֲרֵי", "קִרְיַת", "שְׁמַע", "הֲרֵי", "כָתוּב", "בָּהּ", "וְדִבַּרְתָּ", "בָּם", "וְהִיא", "נֶאֱמֶרֶת", "בְּכָל", "לָשׁוֹן.", "אֶלָּא", "בְגִין", "דִּכְתִיב", "בָּהּ", "אֲמִירָה.", "הֲרֵי", "פָרָשַׁת", "וִידּוּי", "מַעֲשֵׂר", "הֲרֵי", "כָתוּב", "בָּהּ", "אֲמִירָה", "וְהִיא", "נֶאֱמֶרֶת", "בְּכָל", "לָשׁוֹן.", "אָמַר", "רִבִּי", "חַגַּיי.", "נֶאֱמַר", "כָּאן", "נְגִישָׁה.", "וְנֶאֱמַר", "לְהַלָּן", "וְנִגְּשׁוּ", "הַכֹּהֲנִים", "בְּנֵי", "לֵוִי.", "מַה", "נְגִישָׁה", "שֶׁנֶּאֶמְרָה", "לְהַלָּן", "בִּלְשׁוֹן", "הַקּוֹדֶשׁ", "אַף", "כָּאן", "בִּלְשׁוֹן", "הַקּוֹדֶשׁ.", "עַד", "כְּדוֹן", "כְּרִבִּי", "עֲקִיבָה", "דּוּ", "אָמַר.", "לְשׁוֹנוֹת", "רִיבּוּיִין", "הֵן.", "כְּרִבִּי", "יִשְׁמָעֵאל", "דּוּ", "אָמַר.", "לְשׁוֹנוֹת", "כְּפוּלִין", "הֵן.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "אַבָּא.", "נֶאֱמַר", "כָּאן", "נְגִישָׁה.", "וְנֶאֱמַר", "לְהַלָּן", "וְנִגַּשׁ", "מֹשֶׁה", "אֶל", "הָעֲרָפֶל.", "מַה", "נְגִישָׁה", "שֶׁנֶּאֶמְרָה", "לְהַלָּן", "בִּלְשׁוֹן", "הַקּוֹדֶשׁ", "אַף", "כָּאן", "בִּלְשׁוֹן", "הַקּוֹדֶשׁ."]
abbrev israelite2207 (t : String) : Bool := ["judah", "simeon", "benjamin"].contains t
abbrev enemies2207 (a b : String) : Bool := !(israelite2207 a && israelite2207 b)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((context8s1p2.drop 40).take 2 = ["רִבִּי", "חַגַּיי."]) else
  if p = «rabbi-akiva» then decide ((context8s1p2.drop 63).take 2 = ["כְּרִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context8s1p2.drop 70).take 2 = ["כְּרִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((context8s1p2.drop 78).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "אַבָּא."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 38).take 5 = ["עַל", "אוֹיְבֵיכֶם", "וְלֹא", "עַל", "אֲחֵיכֶם."]) ∧
    (enemies2207 "judah" "simeon" = false ∧ enemies2207 "simeon" "benjamin" = false ∧ enemies2207 "judah" "enemy" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 43).take 8 = ["לֹא", "יְהוּדָה", "עַל", "שִׁמְעוֹן", "וְלֹא", "שִׁמְעוֹן", "עַל", "בִּנְיָמִן"]) ∧
    (enemies2207 "judah" "benjamin" = false ∧ enemies2207 "benjamin" "enemy" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HolyTongueForWar
