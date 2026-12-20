import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15:6:1. Compare the two pairs in the Mishnah with the reciprocal contradiction reported by Giddul bar Minyamin in Rav’s name where both reports are admissible. Test only whether a single report defeats another. Apply the distinction following Neḥemya’s teaching to the counted group of women. Compare one opposing woman with one opposing male witness. In the latter comparison cap the group at one. -/
namespace Talmud.ContradictionAndTheCountOfWitnesses
open Catalog

def words : List String := ["משנה:", "עֵד", "אָמַר", "מֵת", "וְעֵד", "אֶחָד", "אָמַר", "לֹא", "מֵת", "אִשָּׁה", "אָמְרָה", "מֵת", "וְאִשָּׁה", "אוֹמֶרֶת", "לֹא", "מֵת", "הֲרֵי", "זוֹ", "לֹא", "תִינָּשֵׂא."]
def context15s6p2 : List String := ["הלכה:", "אָמְרָה", "מֵת", "בַּעֲלִי", "כול׳.", "גִּידֻל", "בַּר", "מִנְיָימִין", "בְּשֵׁם", "רַב.", "בְּכָל", "מָקוֹם", "שֶׁהִכְשִׁירוּ", "עֵדוּת", "הָאִשָּׁה", "בָאִישׁ", "הָאִישׁ", "מַכְחִישׁ", "אֶת", "הָאִשָּׁה", "וְהָאִשָּׁה", "מַכְחֶשֶׁת", "אֶת", "הָאִישׁ.", "נִיתְנֵי.", "עֵד", "אוֹמֵר.", "מֵת.", "וְאִשָּׁה", "אוֹמֶרֶת.", "לֹא", "מֵת.", "אִשָּׁה", "אוֹמֶרֶת.", "מֵת.", "וְעֵד", "אוֹמֵר.", "לֹא", "מֵת.", "תַּנֵּיי", "דְּבֵית", "רִבִּי", "כֵן.", "תַּנֵּי", "בְשֵׁם", "רִבִּי", "נְחֶמְיָה.", "הוֹלְכִין", "אַחַר", "רוֹב", "הָעֵדוּת.", "הֵיךְ", "עֲבִידָה.", "שְׁתֵּי", "נָשִׁים", "וְאִשָּׁה", "אַחַת", "עָשׂוּ", "אוֹתָן", "כִּשְׁנֵי", "עֵדִים", "וְעֵד", "אֶחָד.", "הָדָה", "אַתְּ", "אָמַר", "בְאִשָּׁה", "וְנָשִׁים.", "אֲבָל", "אִם", "הָיוּ", "מֵאָה", "נָשִׁים", "וְעֵד", "אֶחָד", "כְּעֵד", "אִינּוּן."]


def outweighs (sameClass : Bool) (support opposition : Nat) :=
  if sameClass then decide (opposition < support) else decide (opposition < min support 1)

def inPassage (p : Person) : Bool :=
  if p = «giddul-bar-minyamin» then decide ((context15s6p2.drop 5).take 3 = ["גִּידֻל", "בַּר", "מִנְיָימִין"]) else
  if p = «rav» then decide ((context15s6p2.drop 8).take 2 = ["בְּשֵׁם", "רַב."]) else
  if p = «rabbi-nehemiyah» then decide ((context15s6p2.drop 43).take 4 = ["תַּנֵּי", "בְשֵׁם", "רִבִּי", "נְחֶמְיָה."]) else
  false

theorem oneAgainstOne (s : Bool) :
    (inPassage «giddul-bar-minyamin» = true ∧
     inPassage «rav» = true ∧
     (context15s6p2.drop 16).take 8 = ["הָאִישׁ", "מַכְחִישׁ", "אֶת", "הָאִשָּׁה", "וְהָאִשָּׁה", "מַכְחֶשֶׁת", "אֶת", "הָאִישׁ."] ∧
     (words.drop 1).take 19 = ["עֵד", "אָמַר", "מֵת", "וְעֵד", "אֶחָד", "אָמַר", "לֹא", "מֵת", "אִשָּׁה", "אָמְרָה", "מֵת", "וְאִשָּׁה", "אוֹמֶרֶת", "לֹא", "מֵת", "הֲרֵי", "זוֹ", "לֹא", "תִינָּשֵׂא."]) ∧
    (outweighs s 1 1 = false ∧ outweighs (!s) 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem twoAndAHundred (n : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (context15s6p2.drop 53).take 10 = ["שְׁתֵּי", "נָשִׁים", "וְאִשָּׁה", "אַחַת", "עָשׂוּ", "אוֹתָן", "כִּשְׁנֵי", "עֵדִים", "וְעֵד", "אֶחָד."] ∧
     (context15s6p2.drop 68).take 9 = ["אֲבָל", "אִם", "הָיוּ", "מֵאָה", "נָשִׁים", "וְעֵד", "אֶחָד", "כְּעֵד", "אִינּוּן."] ∧
     (words.drop 9).take 11 = ["אִשָּׁה", "אָמְרָה", "מֵת", "וְאִשָּׁה", "אוֹמֶרֶת", "לֹא", "מֵת", "הֲרֵי", "זוֹ", "לֹא", "תִינָּשֵׂא."]) ∧
    ((outweighs true n 1 ≠ outweighs false n 1 ↔ 2 ≤ n) ∧ outweighs true 2 1 = true ∧ outweighs false 100 1 = false) := by
  refine ⟨by decide, ?_⟩
  simp [outweighs] <;> omega

end Talmud.ContradictionAndTheCountOfWitnesses
