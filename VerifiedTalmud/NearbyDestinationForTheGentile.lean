import VerifiedTalmud.Catalog
/-! 1:8:1. The first flag says whether the ruling follows the House of Hillel, the second whether he can reach a nearby place. Shmuel defines the nearby place at 1:8:2, and Rabbi Yohanan assigns Rabbi Akiva’s limit to Rabbi Yosei. They permit it even when he cannot reach a nearby place. -/
namespace Talmud.NearbyDestinationForTheGentile
open Catalog

def words : List String := ["משנה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "אֵין", "מוֹכְרִין", "לַנָּכְרִי", "וְאֵין", "טוֹעֲנִין", "עִמּוֹ", "וְאֵין", "מַגְבִּיהִין", "עָלָיו", "אֶלָּא", "כְּדֵי", "שֶׁיַּגִּיעַ", "לְמָקוֹם", "קָרוֹב.", "וּבֵית", "הִלֵּל", "מַתִּירִין:"]

def context1s8p2 : List String := ["הלכה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים.", "מוֹכְרִין", "לַנָּכְרִי", "כול׳.", "אֵי", "זֶהוּ", "מָקוֹם", "קָרוֹב.", "יָיבֹא", "כַּיי", "דָמַר", "שְׁמוּאֵל.", "כְּגוֹן", "מִן", "חוּטְרָה", "לְנָהָרדֵּעָא.", "אוֹף", "הָכָא", "כֵן.", "אִית", "דְּבָעֵי", "מֵימַר.", "עַד", "שֶׁהוּא", "מַגִּיעַ", "לְבֵיתוֹ.", "וְאִית", "דְּבָעֵי", "מֵימַר.", "עַד", "שֶׁהוּא", "מַגִּיעַ", "לְעִירוֹ.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר.", "כְּדֵי", "שֶׁיֵּצֵא", "מִמְקוֹם", "הַפֶּתַח", "וִיקַדֵּשׁ", "עָלָיו", "הַיּוֹם.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "זוֹ", "דִּבְרֵי", "רִבִּי", "יוֹסֵי.", "וְרִבִּי", "עֲקִיבָה", "בָא", "לְהַכְרִיעַ", "עַל", "דִּבְרֵי", "בֵית", "הִלֵּל.", "אֵין", "נוֹתְנִין", "לְגוֹי", "עַל", "מְנָת", "לַצֵּאת.", "נָטַל", "וְיָצָא", "אֵין", "אַתְּ", "זָקוּק", "לוֹ.", "אֵין", "נוֹתְנִין", "לְכֶלֶב", "עַל", "מְנָת", "לַצֵּאת.", "נָטַל", "וְיָצָא", "אֵין", "אַתְּ", "זָקוּק", "לוֹ."]
abbrev permitted2200 (hillel nearby : Bool) := hillel || nearby
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context1s8p2.drop 13).take 2 = ["דָמַר", "שְׁמוּאֵל."]) else
  if p = «rabbi-akiva» then decide ((context1s8p2.drop 36).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context1s8p2.drop 47).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context1s8p2.drop 51).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 5 = ["אֶלָּא", "כְּדֵי", "שֶׁיַּגִּיעַ", "לְמָקוֹם", "קָרוֹב."]) ∧
    (permitted2200 false n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 3 = ["וּבֵית", "הִלֵּל", "מַתִּירִין:"]) ∧
    (permitted2200 true false = true ∧ permitted2200 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NearbyDestinationForTheGentile
