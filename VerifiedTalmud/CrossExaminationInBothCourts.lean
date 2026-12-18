import VerifiedTalmud.Catalog
/-! 4:1:1. The flag says whether the case is capital. Rabbi Yohanan explains at 4:1:2 that cross-examination in monetary cases protects Israel’s money. The first flag says whether the case is capital, the second whether the opening argues for acquittal. -/
namespace Talmud.CrossExaminationInBothCourts
open Catalog

def words : List String := ["משנה:", "אֶחָד", "דִּינֵי", "מָמוֹנוֹת", "וְאֶחָד", "דִּינֵי", "נְפָשׁוֹת", "בִּדְרִישָׁה", "וּבַחֲקִירָה", "שֶׁנֶּאֱמַר", "מִשְׁפַּט", "אֶחָד", "יִהְיֶה", "לָכֶם.", "מַה", "בֵּין", "דִּינֵי", "מָמוֹנוֹת", "לְדִינֵי", "נְפָשׁוֹת.", "דִּינֵי", "מָמוֹנוֹת", "בִּשְׁלשָׁה", "וְדִינֵי", "נְפָשׁוֹת", "בְּעֶשְׂרִים", "וּשְׁלשָׁה.", "דִּינֵי", "מָמוֹנוֹת", "פּוֹתְחִין", "בֵּין", "לִזְכוּת", "בֵין", "לְחוֹבָה", "וְדִינֵי", "נְפָשׁוֹת", "פּוֹתְחִין", "לִזְכוּת", "וְאֵין", "פּוֹתְחִין", "בְּחוֹבָה."]

def context4s1p2 : List String := ["הלכה:", "אֶחָד", "דִּינֵי", "מָמוֹנוֹת", "כול׳.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "בִּשְׁבִיל", "לָחוּס", "עַל", "מָמוֹן", "יִשְׂרָאֵל", "אָמְרוּ.", "הֵיאַךְ", "אַתָּה", "יוֹדֵעַ", "שֶׁזֶּה", "חַיָיב", "לָזֶה.", "רִבִּי", "חִיָיה", "בַּר", "בָּא", "בְעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "הֵיךְ", "עָבְדִין", "עוֹבְדָא.", "אָמַר", "לֵיהּ.", "כְּרִבִּי", "יוֹחָנָן.", "דְּרִבִּי", "יוֹחָנָן", "אָמַר.", "בִּשְׁבִיל", "לָחוּס", "עַל", "מָמוֹן", "יִשְׂרָאֵל", "אָמְרוּ.", "הֵיאַךְ", "אַתָּה", "יוֹדֵעַ", "שֶׁזֶּה", "חַיָיב", "לָזֶה.", "זְעִיר", "בַּר", "חִינְנָא", "בְשֵׁם", "רִבִּי", "חֲנִינָה", "וְרַב", "יְהוּדָה.", "חַד", "אָמַר.", "וְדָרַשְׁתָּ", "וְחָקַרְתָּ", "וְשָׁאַלְתָּ", "הֵיטֵב.", "וְחַד", "אָמַר.", "צֶדֶק", "צֶדֶק", "תִּרְדּוֹף.", "הָא", "כֵיצַד.", "אִם", "אַתְּ", "רוֹאֶה", "הַדִּין", "שֶׁיּוֹצֵא", "לַאֲמִיתוֹ", "חָקְרֵיהוּ", "וְאִם", "לָאו", "צַדְּקֵיהוּ."]
abbrev judges2199 (capital : Bool) : Nat := if capital then 23 else 3
abbrev mayOpen2199 (capital acquit : Bool) := !capital || acquit
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context4s1p2.drop 6).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-chiyya-b-abba» then decide ((context4s1p2.drop 20).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context4s1p2.drop 54).take 2 = ["רִבִּי", "חֲנִינָה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context4s1p2.drop 56).take 2 = ["וְרַב", "יְהוּדָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 7 = ["דִּינֵי", "מָמוֹנוֹת", "בִּשְׁלשָׁה", "וְדִינֵי", "נְפָשׁוֹת", "בְּעֶשְׂרִים", "וּשְׁלשָׁה."]) ∧
    (judges2199 false = 3 ∧ judges2199 true = 23) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 34).take 7 = ["וְדִינֵי", "נְפָשׁוֹת", "פּוֹתְחִין", "לִזְכוּת", "וְאֵין", "פּוֹתְחִין", "בְּחוֹבָה."]) ∧
    (mayOpen2199 c a = true ↔ c = false ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.CrossExaminationInBothCourts
