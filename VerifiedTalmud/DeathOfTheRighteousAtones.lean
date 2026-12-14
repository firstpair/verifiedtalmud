import VerifiedTalmud.Catalog
/-! 1:1:7. Number Nisan as month 1 and Tishrei as month 7. The second flag marks the death of the righteous. -/
namespace Talmud.DeathOfTheRighteousAtones
open Catalog

def words : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן.", "לָמָּה", "מִיתַת", "בְּנֵי", "אַהֲרֹן", "אֲמוּרָה", "בָעִנְיָין", "וְלֹא", "מֵתוּ", "אֶלָּא", "בְמִילּוּאִים.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "בְּנֵי", "אַהֲרֹן", "בְּאֶחָד", "בְּנִיסָן", "מֵתוּ.", "וְלָמָּה", "הוּא", "מַזְכִּיר", "מִיתָתָן", "בְּיוֹם", "הַכִּיפּוּרִים.", "לְלַמְדָּךְ", "שֶׁכְּשֵׁם", "שֶׁיּוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר", "עַל", "יִשְׂרָאֵל", "כָּךְ", "מִיתָתָן", "שֶׁלְצַדִּיקִים", "מְכַפֶּרֶת", "עַל", "יִשְׂרָאֵל.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "בִּינָה.", "לָמָּה", "סָמַךְ", "הַכָּתוּב", "מִיתַת", "מִרְיָם", "לְפָרֲשַׁת", "פָּרָה.", "לְלַמְדָּךְ", "שֶׁכְּשֵׁם", "שֶׁאֶפֶר", "פָּרָה", "מְכַפֶּרֶת", "עַל", "יִשְׂרָאֵל", "כָּךְ", "מִיתָתָן", "שֶׁלְצַדִּיקִים", "מְכַפֶּרֶת", "עַל", "יִשְׂרָאֵל.", "אָמַר", "רִבִּי", "יוּדָן", "בֵּירִבִּי", "שָׁלוֹם.", "לָמָּה", "סָמַךְ", "הַכָּתוּב", "מִיתַת", "אַהֲרֹן", "לְשִׁיבּוּר", "הַלּוּחוֹת.", "לְלַמְדָּךְ", "שֶׁמִּיתָתָן", "שֶׁלְצַדִּיקִים", "קָשְׁה", "לִפְנֵי", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "כְשִׁיבּוּר", "לוּחוֹת."]

abbrev atones (dayOfAtonement deathOfRighteous : Bool) := dayOfAtonement || deathOfRighteous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["דְּרִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 16).take 3 = ["חִיָיה", "בַּר", "בָּא."]) else
  if p = «aaron» then decide ((words.drop 7).take 1 = ["אַהֲרֹן"]) else
  if p = «miriam» then decide ((words.drop 52).take 1 = ["מִרְיָם"]) else
  false

theorem textualCase (n t : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «aaron» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 19).take 5 = ["בְּנֵי", "אַהֲרֹן", "בְּאֶחָד", "בְּנִיסָן", "מֵתוּ."]) ∧
    (n = 1 → t = 7 → t - n = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «aaron» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 37).take 6 = ["כָּךְ", "מִיתָתָן", "שֶׁלְצַדִּיקִים", "מְכַפֶּרֶת", "עַל", "יִשְׂרָאֵל."]) ∧
    (atones false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeathOfTheRighteousAtones
