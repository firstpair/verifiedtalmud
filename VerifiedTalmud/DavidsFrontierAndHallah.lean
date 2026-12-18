import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 2:1:7. Model the reply to the challenge to Rabbi Yehuda by extending local coverage to an external frontier only after securing the local one. David’s case is precisely the excluded combination. On this reading the prior conquest condition matters only for territory outside the domestic frontier. -/
namespace Talmud.DavidsFrontierAndHallah
open Catalog

def words : List String := ["רַבָּנִין", "דְּקַיְסָרִין", "בְּשֵׁם", "רִבִּי", "חֲנִינָה", "בְּמַחְלוֹקֶת.", "כָּל", "מָקוֹם", "אֲשֶׁר", "תִּדְרֹךְ", "כַּף", "רַגְלֵיכֶם", "בּוֹ", "לָכֶם", "יִהְיֶה.", "אֵין", "בִּכְלָל", "אֶלָּא", "מַה", "שֶׁבִּפְרָט", "וּכְרִבִּי", "יוּדָה.", "מֵתִיבִין", "לְרִבִּי", "יוּדָה", "אִם", "בִּסְפָרֵי", "אֶרֶץ", "יִשְׂרָאֵל", "וְהָכְתִיב", "מֵהַמִּדְבָּר", "וְהַלְּבָנוֹן", "הַזֶּה", "וְעַד", "הַנָּהָר", "הַגָּדוֹל", "נְהַר", "פְּרָת", "כָּל", "אֶרֶץ", "הַחִתִּים", "וְעַד", "הַיָּם", "הַגָּדוֹל", "מְבוֹא", "הַשֶּׁמֶשׁ", "יִהְיֶה", "גְּבוּלְכֶם.", "אֶלָּא", "אִם", "אֵינוֹ", "עִנְיָין", "לִסְפָרֵי", "יִשְׂרָאֵל", "תְּנֵיהוּ", "עִנְיָין", "לִסְפָרֵי", "חוּץ", "לָאָרֶץ.", "מֵעַתָּה", "מַה", "שֶׁהָיָה", "דָוִד", "הוֹלֵךְ", "וּמְכַבֵּשׁ", "בַּאֲרָם", "נַהֲרַיִם", "וּבַאֲרָם", "צוֹבָה", "יְהוּ", "חַיָיבִין", "בְּחַלָּה.", "שַׁנְיָיא", "הִיא", "שֶׁהָיָה", "דָּוִד", "מַנִּיחַ", "סְפָרֵי", "אֶרֶץ", "יִשְׂרָאֵל", "וּמְכַבֵּשׁ", "סְפָרֵי", "חוּץ", "לָאָרֶץ."]

def included (area secured : Bool) := area || secured

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 62).take 1 = ["דָוִד"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["לְרִבִּי", "יוּדָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 2 = ["רִבִּי", "חֲנִינָה"]) else
  false

theorem textualCase (localArea secured : Bool) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «king-david» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 74).take 10 = ["שֶׁהָיָה", "דָּוִד", "מַנִּיחַ", "סְפָרֵי", "אֶרֶץ", "יִשְׂרָאֵל", "וּמְכַבֵּשׁ", "סְפָרֵי", "חוּץ", "לָאָרֶץ."]) ∧
    (included localArea secured = false ↔ localArea = false ∧ secured = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases localArea <;> cases secured <;> decide

theorem consequence (area : Bool) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «king-david» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 10 = ["אִם", "אֵינוֹ", "עִנְיָין", "לִסְפָרֵי", "יִשְׂרָאֵל", "תְּנֵיהוּ", "עִנְיָין", "לִסְפָרֵי", "חוּץ", "לָאָרֶץ."]) ∧
    (included area true ≠ included area false ↔ area = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases area <;> decide

end Talmud.DavidsFrontierAndHallah
