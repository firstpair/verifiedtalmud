import VerifiedTalmud.Catalog
/-! 1:4:2. Comparing Hebrew letters word by word without the vowel points, the three routes through congregation, midst and children of Israel all conclude with the same four words. Searching the full paragraph gives precisely three occurrences, the last closing the paragraph. Compare the location of the objection to the three conclusions. Two conclusions precede the objection and only one follows it. The last follows the introduction of children of Israel. -/
namespace Talmud.SimonAndTheThreeDerivationsOfTen
open Catalog

def words : List String := ["הלכה:", "סַנְהֶדְרִין", "גְּדוֹלָה", "כול׳.", "רִבִּי", "בָּא", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "נֶאֱמַר", "כָּאן", "עֵדָה", "וְנֶאֱמַר", "לְהַלָּן", "עַד", "מָתַי", "לָעֵדָה", "הָרָעָה.", "מַה", "לָעֵדָה", "הָאֲמוּרָה", "לְהַלָּן", "עֲשָׂרָה", "אַף", "כָּאן", "עֲשָׂרָה.", "אָמַר", "רִבִּי", "סִימוֹן.", "נֶאֱמַר", "כָּאן", "תּוֹךְ", "וְנֶאֱמַר", "לְהַלָּן", "תּוֹךְ.", "מַה", "תוֹךְ", "שֶׁנֶּאֱמַר", "לְהַלָּן", "עֲשָׂרָה", "אַף", "כָּאן", "עֲשָׂרָה.", "אָמַר", "לֵיהּ", "רִבִּי", "יֹסֵא", "בֵּירִבִּי", "בּוּן.", "אִם", "מִתּוֹךְ", "אַתְּ", "יְלִיף", "לָהּ", "סַגִּין", "אִינּוּן.", "אֶלָּא", "נֶאֱמַר", "כָּאן", "בְּנֵי", "יִשְׂרָאֵל", "וְנֶאֱמַר", "לְהַלָּן", "בְּנֵי", "יִשְׂרָאֵל", "וַיָּבוֹאוּ", "בְּנֵי", "יִשְׂרָאֵל", "לִשְׁבֹּר", "וגו׳.", "מַה", "בְּנֵי", "יִשְׂרָאֵל", "שֶׁנֶּאֱמַר", "לְהַלָּן", "עֲשָׂרָה", "אַף", "כָּאן", "עֲשָׂרָה."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def hits (n m : Nat) := (List.range words.length).filter fun i => ((words.drop i).take m).map letters == ((words.drop n).take m).map letters
def ten := hits 24 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 29).take 2 = ["רִבִּי", "סִימוֹן."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 3 = ["נֶאֱמַר", "כָּאן", "עֵדָה"] ∧
     (words.drop 31).take 3 = ["נֶאֱמַר", "כָּאן", "תּוֹךְ"] ∧
     (words.drop 59).take 4 = ["נֶאֱמַר", "כָּאן", "בְּנֵי", "יִשְׂרָאֵל"] ∧
     (words.drop 24).take 4 = ["עֲשָׂרָה", "אַף", "כָּאן", "עֲשָׂרָה."]) ∧
    (ten.length = 3 ∧ ten.getLast? = some (words.length - 4)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 3 = ["אָמַר", "רִבִּי", "סִימוֹן."] ∧
     (words.drop 51).take 7 = ["אִם", "מִתּוֹךְ", "אַתְּ", "יְלִיף", "לָהּ", "סַגִּין", "אִינּוּן."] ∧
     (words.drop 58).take 5 = ["אֶלָּא", "נֶאֱמַר", "כָּאן", "בְּנֵי", "יִשְׂרָאֵל"]) ∧
    ((ten.filter (· < 51)).length = 2 ∧ (ten.filter (· > 58)).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SimonAndTheThreeDerivationsOfTen
