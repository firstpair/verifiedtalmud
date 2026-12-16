import VerifiedTalmud.Catalog
/-! 1:1:6. Model a threshold of two on each cloth for the Caesarean argument, holding the period of unawareness fixed. Two allocations of the same total separate the tests. Specialize the multiple garments to two. The single lapse supplies the unit of counting in this analogy. -/
namespace Talmud.ThreadsOnSeparateClothsDuringOneLapse
open Catalog

def words : List String := ["רַבָּנִין", "דְּקַיְסָרִין", "אָמְרִין.", "עַד", "דְּאַתְּ", "מְדַמֵּי", "לָהּ", "לַחֲלָבִים", "דַּמִּינָהּ", "לַשַּׁבָּת.", "שֶׁאִם", "אָרַג", "חוּט", "אֶחָד", "בְּתוֹךְ", "בֶּגֶד", "הַזֶּה", "וְחוּט", "אֶחָד", "בְּתוֹךְ", "בֶּגֶד", "זֶה", "שֶׁמָּא", "אֵינוֹ", "פָטוּר.", "אָרַג", "כַּמָּה", "חוּטִין", "בְּכַמָּה", "בְגָדִים", "בֶּעֶלֵם", "אֶחָד", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת."]

def count1176 (first second : Nat) := if 2 ≤ first ∨ 2 ≤ second then 1 else 0

theorem textualCase  :
    ((words.drop 10).take 15 = ["שֶׁאִם", "אָרַג", "חוּט", "אֶחָד", "בְּתוֹךְ", "בֶּגֶד", "הַזֶּה", "וְחוּט", "אֶחָד", "בְּתוֹךְ", "בֶּגֶד", "זֶה", "שֶׁמָּא", "אֵינוֹ", "פָטוּר."]) ∧
    (1+1 = 2+0 ∧ count1176 1 1 ≠ count1176 2 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    ((words.drop 25).take 11 = ["אָרַג", "כַּמָּה", "חוּטִין", "בְּכַמָּה", "בְגָדִים", "בֶּעֶלֵם", "אֶחָד", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת."]) ∧
    (2 ≤ a → 2 ≤ b → count1176 a b = 1) := by
  refine ⟨by decide, ?_⟩
  intro ha hb
  simp [count1176,ha]

end Talmud.ThreadsOnSeparateClothsDuringOneLapse
