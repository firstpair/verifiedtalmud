import VerifiedTalmud.Catalog
/-! 8:3:13–14. Rebbi Jeremiah in the name of Rebbi Ḥiyya bar Abba: all poisons raise scabs, a snake’s poison kills; flags: the poison is a snake’s, it was consumed. Rebbi Zeïra (rav-zera) felt something on his food, had a light kindled and found a hairlike snakelet before eating; poison not consumed does not kill. -/
namespace Talmud.SnakePoisonAndTheHairlikeSnakelet
open Catalog

def paragraph13 : List String := ["רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "חִיָיה", "בַּר", "בָּא", "כָּל", "הָאֲרָסִין", "מַעֲלִין", "חַטָּטִין", "וְאֵירֶס", "נָחָשׁ", "מֵמִית.", "רִבִּי", "יִרְמְיָה", "שָׁאַל", "לְרִבִּי", "זְעִירָא", "מָרֵי", "שְׁמוּעָתָא", "שָׁאַל", "לֵיהּ."]
def paragraph14 : List String := ["מִתְנַמְנֵם", "הָיָה", "רִבִּי", "זְעִירָא", "הֲוָה", "יְתִיב", "אַיְיכַל", "(וַהֲוָה", "דָמִיךְ)", "[בְּרַמְשָׁא].", "יְהַב", "יָדֵיהּ", "עַל", "תּוּמַנְתָּא", "וָאָמַר", "לוֹן", "אַדְלְקוּן", "בּוֹצִינָא.", "אַדְלְקוּן", "וָאַשְׁכְּחוֹן", "שְׁפוֹפִינָא", "שֶׁהוּא", "דוֹמֶה", "לִשְׂעָרָה", "כָּרִיךְ", "עָלֶיהָ.", "אָמַר", "לֵיהּ", "רְשִׁיעָא", "לֹא", "הֲוִינָא", "זָהִיר", "בָּךְ."]

def words : List String := paragraph13 ++ paragraph14
abbrev deadly (snake drank : Bool) : Bool := snake && drank

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 3).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא"]) else
  if p = «rav-zera» then decide ((words.drop 25).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 7).take 6 = ["כָּל", "הָאֲרָסִין", "מַעֲלִין", "חַטָּטִין", "וְאֵירֶס", "נָחָשׁ"]) ∧
    (deadly true a = a ∧ deadly false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 42).take 5 = ["וָאַשְׁכְּחוֹן", "שְׁפוֹפִינָא", "שֶׁהוּא", "דוֹמֶה", "לִשְׂעָרָה"]) ∧
    (deadly true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SnakePoisonAndTheHairlikeSnakelet
