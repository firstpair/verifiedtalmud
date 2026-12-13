import VerifiedTalmud.Catalog
/-! 1:1:4. The opening formulations before the question to Rabbi Yoḥanan apply a daytime condition and a condition of intention to both stages. Joint satisfaction is unchanged by regrouping the requirements by stage. Assuming both requirements hold at writing, checking that stage alone would miss exactly the cases with at least one failure at signing. This comparison concerns the two opening formulations. -/
namespace Talmud.FourPartsOfTheWitnessStatement
open Catalog

def words : List String := ["עַד", "שֶׁיֹּאמַר.", "בְּפָנַי", "נִכְתַּב", "בַּיּוֹם", "וְנֶחְתַּם", "בַּיּוֹם.", "עַד", "שֶׁיֹּאמַר.", "נִכְתַּב", "לִשְׁמָהּ", "וְנֶחְתַּם", "לִשְׁמָהּ.", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "צָרִיךְ", "שֶׁיְּהֵא", "מַכִּיר", "שְׁמוֹתָן", "שֶׁל", "עֵדִים", "בִּשְׁעַת", "חֲתִימָתָן.", "אָמַר", "לוֹן.", "גּוֹיִם", "לוּקְיָן", "חֲתוּמִין", "עָלָיו.", "וְאַתֶּם", "אוֹמְרִין", "אָכֵין.", "מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן.", "כָּל", "הַגִיטִּין", "הַבָּאִין", "מִמְּדִינַת", "הַיָּם", "אַף", "עַל", "פִּי", "שֶׁשְּׁמוֹתָן", "כְּשֵׁם", "גּוֹיִם", "הֲרֵי", "אֵילּוּ", "כְשֵׁירִין", "מִפְּנֵי", "שֶׁיִּשְׂרָאֵל", "שֶׁבְּחוּצָה", "לָאָרֶץ", "שְׁמוֹתָן", "כִּשְׁמוֹת", "הַגּוֹיִם.", "לֹא", "אָמַר", "אֶלָּא", "שֶׁבְּחוּצָה", "לָאָרֶץ.", "הָא", "שֶׁבְּאֶרֶץ", "יִשְׂרָאֵל", "לֹא.", "מַאי", "כְדוֹן.", "רִבִּי", "בֵּבַי", "בְשֵׁם", "רִבִּי", "אִסִּי.", "עַד", "שֶׁיִּכְתּוֹב.", "בְּמָקוֹם", "יְהוּדָאִיקֵי.", "אִם", "אֵין", "שָׁם", "יְהוּדָאִיקֵי.", "בְּבֵית", "הַכְּנֶסֶת.", "אִם", "אֵין", "שָׁם", "בֵּית", "הַכְּנֶסֶת", "מְצָרֵף", "עֲשָׂרָה", "בְנֵי", "אָדָם.", "אָמַר", "רִבִּי", "אָבִין.", "נוֹחַ", "לִי", "לְקַיְימוֹ", "בְּחוֹתְמָיו", "וְלֹא", "לְצָרֵף", "עֲשָׂרָה", "בְנֵי", "אָדָם.", "מָאי", "כְדוֹן.", "אֲפִילוּ", "בַחֲנוּתָן", "שֶׁלְּיִשְׂרָאֵל."]

def initial (wDay sDay wIntent sIntent : Bool) := wDay && sDay && wIntent && sIntent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (a b c d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 5 = ["בְּפָנַי", "נִכְתַּב", "בַּיּוֹם", "וְנֶחְתַּם", "בַּיּוֹם."] ∧
     (words.drop 9).take 4 = ["נִכְתַּב", "לִשְׁמָהּ", "וְנֶחְתַּם", "לִשְׁמָהּ."]) ∧
    (initial a b c d = ((a && c) && (b && d))) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem consequence (s i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["נִכְתַּב", "בַּיּוֹם", "וְנֶחְתַּם", "בַּיּוֹם."] ∧
     (words.drop 9).take 4 = ["נִכְתַּב", "לִשְׁמָהּ", "וְנֶחְתַּם", "לִשְׁמָהּ."]) ∧
    (initial true s true i = false ↔ s = false ∨ i = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.FourPartsOfTheWitnessStatement
