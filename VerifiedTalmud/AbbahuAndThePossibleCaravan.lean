import VerifiedTalmud.Catalog
/-! 2:5:4. In a model of the objection to Rabbi Abbahu, using possible permission as a sufficient ground expands the actual-permission test only where that possibility has not been realized. The separate prohibition does not by itself settle liability. The passage challenges the principle with an alley breach. If ten and thirteen cubits are the two upper limits, precisely three integral widths pass only the larger test. -/
namespace Talmud.AbbahuAndThePossibleCaravan
open Catalog

def words : List String := ["קַרְפֵּף", "שֶׁיֵּשׁ", "בּוֹ", "עַד", "בֵית", "סְאָתַיִם.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "הוֹאִיל", "וְהוּא", "רָאוּי", "לַתִּיר", "עַל", "יְדֵי", "שְׁיָירָה", "וְזָרַק", "מֵרְשׁוּת", "הָרַבִּים", "לְתוֹכוֹ.", "חַיָיב.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "בָעֵי.", "(לֹא", "לִכְשֶׁתַּתִּירֶנּוּ)", "[לִכְשֶׁתִּירְצוּ]", "שְׁיָירָה.", "לֶאֱסוֹר", "אָסוּר.", "הָא", "חַיָיב", "חַטָּאת", "אֵין", "כָּאן.", "מֵעַתָּה", "מָבוֹי", "שֶׁקּוֹרָתוֹ", "לְמַעֲלָה", "מֵעֶשְׂרִים.", "הוֹאִיל", "וְהוּא", "כָשֵׁר", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוּדָה", "מִשְׁלשׁ", "עֶשְׂרֵה", "וְזָרַק", "מֵרְשׁוּת", "הָרַבִּים", "לְתוֹכוֹ.", "וְחַיָיב.", "מָבוֹי", "שֶׁנִּפְרָץ", "יוֹתֵר", "מֵעֶשֶׂר.", "הוֹאִיל", "וּפִירְצַת", "הַמָּבוֹי", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוּדָה", "מִשְׁלשׁ", "עֶשְׂרֵה", "וְזָרַק", "מֵרְשׁוּת", "הָרַבִּים", "לְתוֹכוֹ.", "חַיָיב."]

def extended (actual possible : Bool) := actual || possible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 7).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 21).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 48).take 2 = ["דְּרִבִּי", "יוּדָה"]) else
  false

theorem textualCase (a p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 7 = ["הוֹאִיל", "וְהוּא", "רָאוּי", "לַתִּיר", "עַל", "יְדֵי", "שְׁיָירָה"] ∧
     (words.drop 31).take 2 = ["לֶאֱסוֹר", "אָסוּר."] ∧
     (words.drop 33).take 5 = ["הָא", "חַיָיב", "חַטָּאת", "אֵין", "כָּאן."]) ∧
    (extended a p ≠ a ↔ a = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 57).take 4 = ["מָבוֹי", "שֶׁנִּפְרָץ", "יוֹתֵר", "מֵעֶשֶׂר."] ∧
     (words.drop 62).take 8 = ["וּפִירְצַת", "הַמָּבוֹי", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוּדָה", "מִשְׁלשׁ", "עֶשְׂרֵה"]) ∧
    ((10 < n ∧ n ≤ 13) ↔ n = 11 ∨ n = 12 ∨ n = 13) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AbbahuAndThePossibleCaravan
