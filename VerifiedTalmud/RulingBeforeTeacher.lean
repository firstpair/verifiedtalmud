import VerifiedTalmud.Catalog
/-! 6:1:7. Record the teacher named for each of the two brothers. The student who ruled before Rabbi Eliezer is anonymous. Only the biblical pair is entered. -/
namespace Talmud.RulingBeforeTeacher
open Catalog

def words : List String := ["תַּנֵּי", "תַּלְמִיד", "שֶׁהוֹרָה", "הֲלָכָה", "לִפְנֵי", "רַבּוֹ", "חַיָיב", "מִיתָה.", "תַּנֵּי", "בְשֵׁם", "רִבִּי", "לִיעֶזֶר", "לֹא", "מֵתוּ", "נָדָב", "וַאֲבִיהוּא", "אֶלָּא", "שֶׁהוֹרוּ", "בִפְנֵי", "מֹשֶׁה", "רַבָּן.", "מַעֲשֶׂה", "בְּתַלֲמִיד", "אֶחָד", "שֶׁהוֹרָה", "לִפְנֵי", "רִבִּי", "לִיעֶזֶר", "רַבּוֹ.", "אָמַר", "לְאִימָּא", "שָׁלוֹם", "אִשְׁתּוֹ", "אֵינוֹ", "יוֹצֵא", "שַׁבָּתוֹ.", "וְלֹא", "יָצָא", "שַׁבָּתוֹ", "עַד", "שֶׁמֵּת.", "אָמְרוּ", "לוֹ", "תַלְמִידָיו", "רִבִּי", "נָבִיא", "אַתָּה.", "אָמַר", "לָהֶן", "לֹא", "נָבִיא", "אָנֹכִי", "וְלֹא", "בֶן", "נָבִיא", "אָנֹכִי", "אֶלָּא", "כָךְ", "אֲנִי", "מְקוּבָּל", "שֶׁכָּל", "תַּלְמִיד", "הַמּוֹרֶה", "הֲלָכָה", "בִּפְנֵי", "רַבּוֹ", "חַיָיב", "מִיתָה.", "תַּנֵּי", "אָסוּר", "לְתַלְמִיד", "לְהוֹרוֹת", "הֲלָכָה", "בִּפְנֵי", "רַבּוֹ", "עַד", "שֶׁיְּהֵא", "רָחוֹק", "מִמֶּנּוּ", "שְׁנֵים", "עָשָׂר", "מִיל", "כְּמַחֲנֶה", "יִשְׂרָאֵל.", "וּמַה", "טַעַם", "וַיַּחֲנוּ", "עַל", "הַיַּרְדֵן", "מִבֵּית", "הַיְּשִׁימוֹת", "עַד", "אָבֵל", "הַשִּׁיטִּים", "וְכַמָּה", "הֵן", "שְׁנֵים", "עָשָׂר", "מִיל.", "כְּהָדָא", "רִבִּי", "תַנְחוּם", "בַּר", "חִיָיה", "הֲוָה", "בְחֵפֶר", "וַהֲווֹן", "שְׁאָלִין", "לֵיהּ", "וְהוּא", "מוֹרֶה", "שְׁאָלִין", "לֵיהּ", "וְהוּא", "מוֹרֶה.", "אָמְרִין", "לֵיהּ", "וְלֹא", "כֵן", "אִילְפָן", "רִבִּי", "שֶׁאָסוּר", "לְתַלְמִיד", "לְהוֹרוֹת", "הֲלָכָה", "לִפְנֵי", "רַבּוֹ", "עַד", "שֶׁיְּהֵא", "רָחוֹק", "מִמֶּנּוּ", "שְׁנֵים", "עָשָׂר", "מִיל", "כְּמַחֲנֶה", "יִשְׂרָאֵל.", "וְהָא", "רִבִּי", "מָנָא", "רַבָּךְ", "יְתִיב", "בְּצִיפּוֹרִין.", "אָמַר", "לוֹן", "יֵיתִי", "דְלָא", "יָדְעִית.", "מִן", "הַהִיא", "שַׁעְתָּא", "לָא", "אוֹרֵי."]

abbrev teacherOf (p : Person) : Option Person := if p = «nadav» ∨ p = «abihu» then some «moses» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 1 = ["לִיעֶזֶר"]) else
  if p = «nadav» then decide ((words.drop 14).take 1 = ["נָדָב"]) else
  if p = «abihu» then decide ((words.drop 15).take 1 = ["וַאֲבִיהוּא"]) else
  if p = «moses» then decide ((words.drop 19).take 1 = ["מֹשֶׁה"]) else
  if p = «ema-shalom» then decide ((words.drop 30).take 2 = ["לְאִימָּא", "שָׁלוֹם"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «nadav» = true ∧
     inPassage «abihu» = true ∧
     inPassage «moses» = true ∧
     inPassage «ema-shalom» = true ∧
     (words.drop 12).take 8 = ["לֹא", "מֵתוּ", "נָדָב", "וַאֲבִיהוּא", "אֶלָּא", "שֶׁהוֹרוּ", "בִפְנֵי", "מֹשֶׁה"]) ∧
    (teacherOf «nadav» = some «moses» ∧ teacherOf «abihu» = some «moses») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «nadav» = true ∧
     inPassage «abihu» = true ∧
     inPassage «moses» = true ∧
     inPassage «ema-shalom» = true ∧
     (words.drop 21).take 7 = ["מַעֲשֶׂה", "בְּתַלֲמִיד", "אֶחָד", "שֶׁהוֹרָה", "לִפְנֵי", "רִבִּי", "לִיעֶזֶר"]) ∧
    (teacherOf «rabbi-eliezer-b-hyrcanus» = none ∧ teacherOf «moses» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RulingBeforeTeacher
