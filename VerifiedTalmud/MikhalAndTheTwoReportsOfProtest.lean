import VerifiedTalmud.Catalog
/-! 2:3:9. Normalize the two closing formulas. Removing just the opening negative from the first leaves exactly the three words at the end of the second account. Track the first names or identifying phrases in each account. The order of Mikhal and Jonah’s wife reverses in the reply. -/
namespace Talmud.MikhalAndTheTwoReportsOfProtest
open Catalog

def words : List String := ["נָשִׁים", "מְנַיִין", "וְלִמַּדְתֶּם", "אוֹתָם", "אֶת", "בְּנֵיכֶם", "וְלֹא", "אֶת", "בְּנוֹתֵיכֶם.", "אֵת", "שֶׁהוּא", "חַיָיב", "בְּתַלְמוּד", "תּוֹרָה", "חַיָיב", "בִּתְפִילִּין.", "נָשִׁים", "שֶׁאֵינָן", "חַיָיבוֹת", "בְּתַלְמוּד", "תּוֹרָה", "אֵינָן", "חַיָיבִין", "בִּתְפִילִּין.", "הָתִיבוּן", "הֲרֵי", "מִיכַל", "בַּת", "כּוּשִׁי", "הָיְתָה", "לוֹבֶשֶׁת", "תְּפִילִּין.", "וְאִשְׁתּוֹ", "שֶׁל", "יוֹנָה", "הָיְתָה", "עוֹלָה", "לִרְגָּלִים", "וְלֹא", "מִיחוּ", "בְּיָדֶיהָ", "חֲכָמִים.", "רִבִּי", "חִזְקִיָּה", "בְשֵׁם", "רִבִּי", "אַבָּהוּ", "אִשְתּוֹ", "שֶׁל", "יוֹנָה", "הוּשְׁבָה.", "מִיכַל", "בַּת", "כּוּשִׁי", "מִיחוּ", "בְיָדֶיהָ", "חֲכָמִים."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def firstReport := ((words.drop 38).take 4).map letters
def laterReport := ((words.drop 39).take 3).map letters
def closing := ((words.drop (words.length-3)).map letters)

def inPassage (p : Person) : Bool :=
  if p = «mikhal» then decide ((words.drop 26).take 3 = ["מִיכַל", "בַּת", "כּוּשִׁי"]) else
  if p = «rabbi-hizkiyah» then decide ((words.drop 42).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 45).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem textualCase  :
    (inPassage «mikhal» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 26).take 6 = ["מִיכַל", "בַּת", "כּוּשִׁי", "הָיְתָה", "לוֹבֶשֶׁת", "תְּפִילִּין."] ∧
     (words.drop 38).take 4 = ["וְלֹא", "מִיחוּ", "בְּיָדֶיהָ", "חֲכָמִים."] ∧
     (words.drop 51).take 6 = ["מִיכַל", "בַּת", "כּוּשִׁי", "מִיחוּ", "בְיָדֶיהָ", "חֲכָמִים."]) ∧
    (firstReport = ["ולא".toList] ++ closing ∧ closing = laterReport ∧ closing.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mikhal» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 32).take 6 = ["וְאִשְׁתּוֹ", "שֶׁל", "יוֹנָה", "הָיְתָה", "עוֹלָה", "לִרְגָּלִים"] ∧
     (words.drop 47).take 4 = ["אִשְתּוֹ", "שֶׁל", "יוֹנָה", "הוּשְׁבָה."] ∧
     (words.drop 51).take 4 = ["מִיכַל", "בַּת", "כּוּשִׁי", "מִיחוּ"]) ∧
    (([26, 32, 47, 51] : List Nat).Pairwise (· < ·)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MikhalAndTheTwoReportsOfProtest
