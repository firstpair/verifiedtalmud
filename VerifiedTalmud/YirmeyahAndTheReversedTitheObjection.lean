import VerifiedTalmud.Catalog
/-! 4:6:10. Comparing the Hebrew letters of each word without vowel points or punctuation, both formulations of the position about ownership repeat twice. Their final seven words are identical and their first words differ. The two negative formulations fall between the affirmative ones. The first report moves from affirmative to negative, and the second reverses the order. -/
namespace Talmud.YirmeyahAndTheReversedTitheObjection
open Catalog

def words : List String := ["רִבִּי", "לָעְזָר", "שָׁאַל", "וְאֵין", "לוֹ", "קִנְיַין", "נְכָסִים.", "לָא", "עַל", "הָדָא", "אִיתְאֲמָרָת", "אֶלָּא", "עַל", "הָדָא.", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "כְּמָאן", "דְּאָמַר", "יֵשׁ", "קִנְיָין", "לְגוֹי", "בְּאֶרֶץ", "יִשְׂרָאֵל", "לְפוֹטְרוֹ", "מִן", "הַמַּעְשְׂרוֹת.", "בְּרַם", "כְּמָאן", "דָּמַר", "אֵין", "קִנְיָין", "לְגוֹי", "בְּאֶרֶץ", "יִשְׂרָאֵל", "לְפוֹטְרוֹ", "מִן", "הַמַּעְשְׂרוֹת", "עֲלֵיהּ", "רִבִּי", "לָעְזָר", "שְׁאִיל", "וְאֵין", "לוֹ", "קִנְיַין", "נְכָסִים.", "רִבִּי", "חֲנִינָא", "בְשֵׁם", "רִבִּי", "פִינְחָס", "אַף", "קַדְמִיָיתָא", "עַל", "דְּרִבִּי", "יוֹסֵי", "מַקְשִׁי", "דְּרִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "כְּמָאן", "דְּאָמַר", "אֵין", "קִנְיָין", "לְגוֹי", "בְּאֶרֶץ", "יִשְׂרָאֵל", "לְפוֹטְרוֹ", "מִן", "הַמַּעְשְׂרוֹת.", "בְּרַם", "כְּמָאן", "דְּאָמַר", "יֵשׁ", "קִנְיָין", "לְגוֹי", "בְּאֶרֶץ", "יִשְׂרָאֵל", "לְפוֹטְרוֹ", "מִן", "הַמַּעְשְׂרוֹת", "עֲלֵיהּ", "רִבִּי", "אֶלְעָזָר", "שְׁאַל", "וְאֵין", "לוֹ", "קִנְיַין", "נְכָסִים."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def starts (needle : List (List Char)) := (List.range words.length).filter fun i => ((words.drop i).take needle.length).map letters == needle
def phrase := ((words.drop 23).take 8).map letters
def negated := ((words.drop 68).take 8).map letters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 16).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 8 = ["יֵשׁ", "קִנְיָין", "לְגוֹי", "בְּאֶרֶץ", "יִשְׂרָאֵל", "לְפוֹטְרוֹ", "מִן", "הַמַּעְשְׂרוֹת."] ∧
     (words.drop 68).take 8 = ["אֵין", "קִנְיָין", "לְגוֹי", "בְּאֶרֶץ", "יִשְׂרָאֵל", "לְפוֹטְרוֹ", "מִן", "הַמַּעְשְׂרוֹת."]) ∧
    (phrase.tail = negated.tail ∧ phrase.head? ≠ negated.head? ∧ (starts phrase).length = 2 ∧ (starts negated).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 5 = ["רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן"] ∧
     (words.drop 55).take 2 = ["אַף", "קַדְמִיָיתָא"] ∧
     (words.drop 87).take 4 = ["עֲלֵיהּ", "רִבִּי", "אֶלְעָזָר", "שְׁאַל"]) ∧
    (starts phrase = [23,79] ∧ starts negated = [34,68] ∧ 23 < 34 ∧ 68 < 79) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YirmeyahAndTheReversedTitheObjection
