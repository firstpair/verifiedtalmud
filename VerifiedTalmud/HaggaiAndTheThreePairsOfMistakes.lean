import VerifiedTalmud.Catalog
/-! 8:1:3. Each of the six indicated positions in the three comparisons starts with the same three-word opening. All six precede the remark that no one answered. Both suggestions use precisely the same five words. The first is already present before Yose arrives, in keeping with the closing report that the questioner resolved the difficulty. -/
namespace Talmud.HaggaiAndTheThreePairsOfMistakes
open Catalog

def words : List String := ["רִבִּי", "חַגַּיי", "שָָׁאַל", "לַחֲבֵרַיָיה", "מְנַיִן", "לָאוֹכֵל", "בִּרְשׁוּת", "שֶׁהוּא", "פָטוּר.", "מַה", "בֵּין", "סָבוּר", "שֶׁהוּא", "חוּלִין", "וְנִמְצָא", "תְרוּמָה", "שֶׁהוּא", "חַיָיב.", "מַה", "בֵּין", "סָבוּר", "שֶׁהוּא", "יִשְׂרָאֵל", "וְנִמְצָא", "כֹהֵן", "שֶׁהוּא", "פָטוּר.", "אָמְרִין", "לֵיהּ", "מֵהוֹרַיַית", "בֵּית", "דִּין.", "אָמַר", "לוֹן", "עוֹד", "צְרִיכָה", "לִי.", "מַה", "בֵּין", "סָבוּר", "שֶׁהוּא", "חוֹל", "וְנִמְצָא", "שַׁבָּת", "שֶׁהוּא", "חַיָיב.", "מַה", "בֵּין", "סָבוּר", "שֶׁהוּא", "פֶּסַח", "וְנִמְצָא", "שְׁלָמִים", "שֶׁהוּא", "פָטוּר.", "אָמְרוּן", "לֵיהּ", "מִשּׁוֹחֵט", "בִּרְשׁוּת.", "אָמַר", "לוֹן", "עוֹד", "צְרִיכָה", "לִי.", "מַה", "בֵּין", "סָבוּר", "שֶׁהוּא", "שׁוּמָּן", "וְנִמְצָא", "חֵלֶב", "שֶׁהוּא", "חַיָיב.", "מַה", "בֵּין", "סָבוּר", "שֶׁהוּא", "אָסוּר", "וְנִמְצָא", "מוּתָּר", "שֶׁהוּא", "פָטוּר.", "לֹא", "אֲגִיבוּ", "מַה.", "אָמַר", "לוֹן", "נִמְלָכִין", "מִינָן", "אוֹ", "הוֹדַע", "אֵלָיו", "חַטָּאתוֹ", "וְהֵבִיא.", "הַשָּׁב", "מִידִיעָתוֹ", "חַיָיב", "עַל", "שִׁגְגָתוֹ.", "יָצָא", "זֶה", "שֶׁאֲפִילוּ", "יָדַע", "אֵינוֹ", "פוֹרֵשׁ.", "עָאַל", "רִבִּי", "יוֹסֵי", "לְגַבּוֹן", "אָמַר", "לוֹן", "לָמָּה", "לֹא", "אַמְרִיתוּ", "לֵיהּ", "אוֹ", "הוֹדַע", "אֵלָיו", "חַטָּאתוֹ", "וְהֵבִיא.", "אָמְרִין", "לֵיהּ", "הוּא", "קְשִׁיתָהּ", "וְהוּא", "קִיְימָהּ."]

def starts : List Nat := [9,18,37,46,64,73]
def phrase := (words.drop 9).take 3
def hits := starts.filter fun i => (words.drop i).take 3 == phrase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 1).take 1 = ["חַגַּיי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 107).take 1 = ["יוֹסֵי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 4).take 5 = ["מְנַיִן", "לָאוֹכֵל", "בִּרְשׁוּת", "שֶׁהוּא", "פָטוּר."] ∧
     (words.drop 34).take 3 = ["עוֹד", "צְרִיכָה", "לִי."] ∧
     (words.drop 64).take 5 = ["מַה", "בֵּין", "סָבוּר", "שֶׁהוּא", "שׁוּמָּן"]) ∧
    (hits.length = 2 * 3 ∧ hits.Nodup ∧ hits.getLast?.getD 0 < 82) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 89).take 5 = ["אוֹ", "הוֹדַע", "אֵלָיו", "חַטָּאתוֹ", "וְהֵבִיא."] ∧
     (words.drop 105).take 3 = ["עָאַל", "רִבִּי", "יוֹסֵי"] ∧
     (words.drop 122).take 4 = ["הוּא", "קְשִׁיתָהּ", "וְהוּא", "קִיְימָהּ."]) ∧
    (let q := (words.drop 89).take 5; let i := 111 + 4; q = (words.drop i).take 5 ∧ 89 < 105 ∧ 105 < i) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaggaiAndTheThreePairsOfMistakes
