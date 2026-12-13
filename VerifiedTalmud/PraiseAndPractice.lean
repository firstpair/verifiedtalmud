import VerifiedTalmud.Catalog
/-! 5:2:5. The first argument infers practice from Rabbi Yehoshua’s praise of Rabbi Akiva. Given the praise, the inference turns on whether the praise concerns practice. The Caesarean reading allows praise of interpretation alone. It blocks the inference precisely where praise was otherwise sufficient. -/
namespace Talmud.PraiseAndPractice
open Catalog

def words : List String := ["תַּמָּן", "אָמְרִין.", "מִמָּה", "שֶׁקִּילֵּס", "רִבִּי", "יְהוֹשֻׁעַ", "אֶת", "רִבִּי", "עֲקִיבָה", "הָדָא", "אָמְרָה.", "הֲלָכָה", "כְיוֹצֵא", "בוֹ.", "רַבָּנִן", "דְּקַיְסָרִין", "אָמְרִין.", "לְמִדְרָשׁוֹ", "קִילְּסוֹ.", "אֲבָל", "לְמַעֲשֶׂה", "אֵין", "הֲלָכָה", "כְיוֹצֵא", "בוֹ.", "דָּמַר", "רִבִּי", "אָחָא", "רִבִּי", "מַיְישָׁא", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "לוֹקִין", "עַל", "הַשְּׁלִישִׁי", "שֶׁבְּמַעֲשׂה", "וַאֲפִילוּ", "כְּרִבִּי", "עֲקִיבָה.", "רִבִּי", "יוּדָן", "בְשֵׁם", "רִבִּי", "אִילַי.", "וַאֲפִילוּ", "כְּרִבִּי", "עֲקִיבָה", "אֵינָן", "לוֹקִין.", "לָמָּה.", "טְבוּל", "יוֹם", "פּוֹסֵל", "וְהַשֵּׁינִי", "פּוֹסֵל.", "מַה", "טְבוּל", "יוֹם", "אֵין", "לוֹ", "מַגַּע", "אֶצֶל", "הַחוּלִין.", "אַף", "הַשֵּׁינִי", "אֵין", "לוֹ", "מַגַּע", "אֶצֶל", "הַחוּלִין.", "אָמַר", "רִבִּי", "אֶלְעָזָר.", "כְּמִינְיָין", "הַחוּלִין", "כָּךְ", "מִינְיָין", "הַמַּעֲשֵׂר.", "וְאַתְיָיא", "כַּיי", "דָּמַר", "רִבִּי", "יוֹנָה", "רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "בָּכַל", "חוּלִין", "אֲנָן", "קַיָימִין.", "וְאָהֵן", "פִּירְקָא", "מַעֲשֵׂר", "אִינּוּן.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וַאֲפִילוּ", "רִאשׁוֹן", "שֶׁבּוֹ", "אֵינוֹ", "מְחוּוָר.", "לֹא", "אוֹכַל", "אֵין", "כְּתִיב", "כָּאן", "אֶלָּא", "לֹא", "אָכַלְתִּי.", "אָמַר", "רִבִּי", "אַבָּא", "מָרִי.", "מִכֵּיוָן", "דִּכְתִיב", "כְּכָל", "מִצְוֹתֶיךָ", "אֲשֶׁר", "צִוִּיתָנִי.", "כְּמִי", "שֶׁאֵינוֹ", "מְחוּוָר."]

def inferPractice (praise practical : Bool) := praise && practical

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 4).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  if p = «rabbi-akiva» then decide ((words.drop 7).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 7 = ["מִמָּה", "שֶׁקִּילֵּס", "רִבִּי", "יְהוֹשֻׁעַ", "אֶת", "רִבִּי", "עֲקִיבָה"] ∧
     (words.drop 11).take 3 = ["הֲלָכָה", "כְיוֹצֵא", "בוֹ."]) ∧
    (inferPractice true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 8 = ["לְמִדְרָשׁוֹ", "קִילְּסוֹ.", "אֲבָל", "לְמַעֲשֶׂה", "אֵין", "הֲלָכָה", "כְיוֹצֵא", "בוֹ."]) ∧
    (inferPractice p true ≠ inferPractice p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PraiseAndPractice
