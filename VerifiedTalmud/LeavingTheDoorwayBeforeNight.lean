import VerifiedTalmud.Catalog
/-! 1:8:2. If leaving the doorway precedes reaching town and reaching town precedes arriving home, enough time for home meets all three tests, including Rabbi Akiva’s. Time sufficient under the doorway test alone lies between departure and arrival in town, excluding the latter endpoint. -/
namespace Talmud.LeavingTheDoorwayBeforeNight
open Catalog

def words : List String := ["הלכה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים.", "מוֹכְרִין", "לַנָּכְרִי", "כול׳.", "אֵי", "זֶהוּ", "מָקוֹם", "קָרוֹב.", "יָיבֹא", "כַּיי", "דָמַר", "שְׁמוּאֵל.", "כְּגוֹן", "מִן", "חוּטְרָה", "לְנָהָרדֵּעָא.", "אוֹף", "הָכָא", "כֵן.", "אִית", "דְּבָעֵי", "מֵימַר.", "עַד", "שֶׁהוּא", "מַגִּיעַ", "לְבֵיתוֹ.", "וְאִית", "דְּבָעֵי", "מֵימַר.", "עַד", "שֶׁהוּא", "מַגִּיעַ", "לְעִירוֹ.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר.", "כְּדֵי", "שֶׁיֵּצֵא", "מִמְקוֹם", "הַפֶּתַח", "וִיקַדֵּשׁ", "עָלָיו", "הַיּוֹם.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "זוֹ", "דִּבְרֵי", "רִבִּי", "יוֹסֵי.", "וְרִבִּי", "עֲקִיבָה", "בָא", "לְהַכְרִיעַ", "עַל", "דִּבְרֵי", "בֵית", "הִלֵּל.", "אֵין", "נוֹתְנִין", "לְגוֹי", "עַל", "מְנָת", "לַצֵּאת.", "נָטַל", "וְיָצָא", "אֵין", "אַתְּ", "זָקוּק", "לוֹ.", "אֵין", "נוֹתְנִין", "לְכֶלֶב", "עַל", "מְנָת", "לַצֵּאת.", "נָטַל", "וְיָצָא", "אֵין", "אַתְּ", "זָקוּק", "לוֹ."]

def enough (left needed : Nat) := needed ≤ left

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 36).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 47).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (door town home n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 4 = ["עַד", "שֶׁהוּא", "מַגִּיעַ", "לְבֵיתוֹ."] ∧
     (words.drop 32).take 4 = ["עַד", "שֶׁהוּא", "מַגִּיעַ", "לְעִירוֹ."] ∧
     (words.drop 39).take 7 = ["כְּדֵי", "שֶׁיֵּצֵא", "מִמְקוֹם", "הַפֶּתַח", "וִיקַדֵּשׁ", "עָלָיו", "הַיּוֹם."]) ∧
    (door ≤ town → town ≤ home → enough n home → enough n town ∧ enough n door) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

theorem consequence (door town n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 4 = ["עַד", "שֶׁהוּא", "מַגִּיעַ", "לְעִירוֹ."] ∧
     (words.drop 36).take 10 = ["רִבִּי", "עֲקִיבָה", "אוֹמֵר.", "כְּדֵי", "שֶׁיֵּצֵא", "מִמְקוֹם", "הַפֶּתַח", "וִיקַדֵּשׁ", "עָלָיו", "הַיּוֹם."]) ∧
    ((enough n door ∧ ¬ enough n town) ↔ door ≤ n ∧ n < town) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

end Talmud.LeavingTheDoorwayBeforeNight
