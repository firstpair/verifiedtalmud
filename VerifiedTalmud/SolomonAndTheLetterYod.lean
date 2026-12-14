import VerifiedTalmud.Catalog
/-! 2:6:7. Solomon and a thousand like him. Rabbi Yehoshua ben Levi says the letter yod of the word for adding accused him; Rabbi Yose ben Ḥanina tells of the angel who took his throne. A testament void in part is void altogether, and Solomon sought to uproot one letter of it. -/
namespace Talmud.SolomonAndTheLetterYod
open Catalog

def words : List String := ["כָּתוּב", "לִשְׂחוֹק", "אָמַרְתִּי", "מְהוֹלָל.", "אָמַר", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "לִשְׁלֹמֹה.", "מָה", "עֲטָרָה", "זוֹ", "בְרֹאשְׁךָ.", "רֵד", "מִכִּסְאִי.", "רִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה", "אָמַר.", "בְּאוֹתָהּ", "שָׁעָה", "יָרַד", "מַלְאָךְ", "וְנִדְמֶה", "כִדְמוּת", "שְׁלֹמֹה", "וְהֶעֱמִידוֹ", "מִכִּסְאוֹ", "וְיָשַׁב", "תַּחְתָּיו.", "וְהָיָה", "מְחַזֵּר", "עַל", "בָּתֵּי", "כְּנֵיסִיּוֹת", "וּבָתֵּי", "מִדְרָשׁוֹת", "וְאוֹמֵר", "אֲנִי", "קֹהֶלֶת", "הָיִיתִי", "מֶלֶךְ", "עַל", "יִשְׂרָאֵל", "בִּירוּשָׁלָם.", "וַהֲווּ", "מָרִין", "לֵיהּ.", "מַלְכָּא", "יְתִיב", "עַל", "בִּסֶּילְּיוֹן", "דִּידֵיהּ", "וְתֵימַר", "אֲנִי", "קֹהֶלֶת.", "וְהָיוּ", "מַכִּין", "אוֹתוֹ", "בְקָנֶה", "וּמֵבִיאִין", "לְפָנָיו", "קְעָרַת", "גְּרִיסִין.", "בְּאוֹתָהּ", "שָׁעָה", "אָמַר", "וְזֶה", "הָיָה", "חֶלְקִי.", "אִית", "דָּמְרִין.", "חוּטְרָא.", "וְאִית", "דָּמְרִין.", "קַנְיָא.", "וְאִית", "דָּמְרִין.", "קוֹשַׁרְתֵּיהּ.", "וּמִי", "קִיטְרְגוֹ.", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "יוֹ״ד", "שֶׁבְּיַרְבֶּה", "קִיטְרְגוֹ.", "תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "עָלָה", "סֵפֶר", "מִשְׁנֶה", "תוֹרָה", "וְנִשְׁתַּטַּח", "לִפְנֵי", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא.", "אָמַר", "לְפָנָיו.", "רִבּוֹן", "הָעוֹלָם.", "כָּתַבְתָּה", "בְתוֹרָתָךְ.", "כָּל", "דִּיַיתֵיקֵי", "שֶׁבָּטְלָה", "מִקְצָתָהּ", "בָּטְלָה", "כּוּלָּהּ.", "וַהֲרֵי", "שְׁלֹמֹה", "מְבַקֵּשׁ", "לַעֲקוֹר", "יוֹ״ד", "מִמֶּנִּי.", "אָמַר", "לָהּ", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא.", "שְׁלֹמֹה", "וְאֶלֶף", "כְּיוֹצֵא", "בוֹ", "בְטֵילִין", "וְדָבָר", "מִמָּךְ", "אֵינוֹ", "בָטֵל."]

abbrev wholeVoid (isTestament partVoided : Bool) := isTestament && partVoided

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 116).take 3 = ["וַהֲרֵי", "שְׁלֹמֹה", "מְבַקֵּשׁ"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 15).take 4 = ["רִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 82).take 4 = ["אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 90).take 4 = ["תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן"]) else
  false

theorem textualCase (solomon others : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 127).take 8 = ["שְׁלֹמֹה", "וְאֶלֶף", "כְּיוֹצֵא", "בוֹ", "בְטֵילִין", "וְדָבָר", "מִמָּךְ", "אֵינוֹ"]) ∧
    (solomon = 1 → others = 1000 → solomon + others = 1001 ∧ 0 < solomon + others) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 110).take 5 = ["כָּל", "דִּיַיתֵיקֵי", "שֶׁבָּטְלָה", "מִקְצָתָהּ", "בָּטְלָה"]) ∧
    (wholeVoid true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SolomonAndTheLetterYod
