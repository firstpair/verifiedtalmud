import VerifiedTalmud.Catalog
/-! 7:2:6–7. They found six derivatives for each category; with the mishna’s forty less one categories that makes 234. Rebbi Ḥiyya’s own list puts six harvesting acts under harvesting; Rebbi Sidor tells a parallel story of a student of Rebbi Simai. To teach that one who did all of them in a single oblivion is liable only once. The model counts sin offerings as the number of oblivions once any category was done. -/
namespace Talmud.SixMonthsOnTheChapter
open Catalog

def paragraph6 : List String := ["בְּנוֹי", "דְרִבִּי", "חִיָיא", "רוֹבָא", "עָבְדָן", "הֲוֵויי", "בְהָדֵין", "פִירְקָא", "שִׁיתָא", "יַרְחִין.", "אַפְקוֹן", "מִינֵּיהּ", "שִׁית", "מִילִּין", "עַל", "כָּל", "חָדָא", "וְחָדָא.", "בְּנוֹי", "דְרִבִּי", "חִיָיא", "רוֹבָא", "הֲוֵויי", "בְשִׁיטַּת", "אֲבוּהוֹן.", "דְּתַנֵּי", "רִבִּי", "חִיָיא.", "הַקּוֹצֵר", "הַבּוֹצֵר", "הַמּוֹסֵק", "הַגּוֹדֵד", "הַתּוֹלֵשׁ", "הָאוֹרֶה", "כּוּלְּהֹן", "מִשּׁוּם", "קוֹצֵר.", "אָמַר", "רִבִּי", "סִידוֹר.", "יְהוּדָה", "בְּרִבִּי", "עָבְדִין", "הֲוֵויי", "בְּמַכְשִׁירִין", "שִׁיתָא", "יַרְחִין.", "בְּסוֹפָא", "אֲתַא", "חַד", "תַּלְמִיד", "מִן", "דְּרִבִּי", "סִימַאי", "וּשְׁאִיל", "לֵיהּ", "וְלָא", "אַגִּיבֵיהּ.", "אָמַר.", "נִיכָּר", "הוּא", "זֶה", "שֶׁלֹּא", "עָבַר", "עַל", "פִּיתְחָהּ", "שֶׁלַּתּוֹרָה."]
def paragraph7 : List String := ["אַרְבָּעִים", "אֲבוֹת", "מְלָאכוֹת", "חָסֵר", "אַחַת.", "לֵיידָא", "מִילָּה.", "שֶׁאִם", "עֲשָׂאָן", "כּוּלָּם", "בְּעֶלֶם", "אֶחָד", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת."]

def words : List String := paragraph6 ++ paragraph7
abbrev derivatives (categories perCategory : Nat) : Nat := categories * perCategory
abbrev stater : Person := «rabbi-chiyya»
abbrev narrator : Person := «rebbi-sidor»
abbrev teacherOfQuestioner : Person := «rebbi-simai»
abbrev liabilities (categoriesDone oblivions : Nat) : Nat := if categoriesDone = 0 then 0 else oblivions

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 2 = ["דְרִבִּי", "חִיָיא"]) else
  if p = «rebbi-sidor» then decide ((words.drop 38).take 2 = ["רִבִּי", "סִידוֹר."]) else
  if p = «rebbi-simai» then decide ((words.drop 52).take 2 = ["דְּרִבִּי", "סִימַאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rebbi-sidor» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 10).take 8 = ["אַפְקוֹן", "מִינֵּיהּ", "שִׁית", "מִילִּין", "עַל", "כָּל", "חָדָא", "וְחָדָא."]) ∧
    (stater = «rabbi-chiyya» ∧ narrator = «rebbi-sidor» ∧ teacherOfQuestioner = «rebbi-simai» ∧ derivatives (40 - 1) 6 = 234) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rebbi-sidor» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 74).take 9 = ["שֶׁאִם", "עֲשָׂאָן", "כּוּלָּם", "בְּעֶלֶם", "אֶחָד", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת."]) ∧
    (40 - 1 = 39 ∧ liabilities (40 - 1) 1 = 1 ∧ liabilities (40 - 1) 2 = 2 ∧ liabilities 0 1 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixMonthsOnTheChapter
