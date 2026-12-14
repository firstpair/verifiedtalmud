import VerifiedTalmud.Catalog
/-! 4:1:8. The flags mark a spoken designation and a designation by lot. He accepts either. Number the days from today as zero. The case sets one goat today and the other tomorrow. -/
namespace Talmud.GoatLotsDesignation
open Catalog

def words : List String := ["לַיי.", "לְרַבּוֹת", "שָׂעִיר", "הַמִּשְׁתַּלֵּחַ", "שֶׁיְּהֵא", "פָסוּל", "מִשּׁוּם", "מְחוּסָּר", "זְמַן.", "וְאַתְיָא", "כַיי", "דָמַר", "רִבִּי", "יוֹחָנָן.", "קוֹבְעָן", "אֲפִילוּ", "בַפֶּה.", "סָבְרִין", "מֵימַר.", "אֲפִילוּ", "אֶחָד", "הַיּוֹם", "וְאֶחָד", "לְמָחָר.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "דּוּ", "אָמַר", "אֲפִילוּ", "אֶחָד", "הַיּוֹם", "וְאֶחָד", "לְמָחָר.", "נִיחָא.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יַנַּאי", "לְאֵי", "זֶה", "דָבָר", "נֶאֱמַר", "גּוֹרָלוֹת.", "וְחָשׁ", "לוֹמַר.", "שֶׁמָּא", "יַעֲלֶה", "לַשֵּׁם.", "פָּתַר", "לָהּ", "בְּרוֹצֶה", "לְהַגְרִיל."]

abbrev fixed (byMouth byLot : Bool) := byMouth || byLot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-yannai» then decide ((words.drop 39).take 1 = ["יַנַּאי"]) else
  false

theorem textualCase (m l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 14).take 3 = ["קוֹבְעָן", "אֲפִילוּ", "בַפֶּה."]) ∧
    (fixed m l = false ↔ m = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases l <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 19).take 5 = ["אֲפִילוּ", "אֶחָד", "הַיּוֹם", "וְאֶחָד", "לְמָחָר."]) ∧
    (a = 0 → b = 1 → b - a = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GoatLotsDesignation
