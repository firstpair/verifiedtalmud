import VerifiedTalmud.Catalog
/-! 9:7:1. Record a tie for the two opposing witnesses and likewise for the women in the Mishnah. Giddul bar Binyamin in Rav’s name discusses the reach of contradiction when testimony is admitted. For the two stated unequal groups use the direction of the majority discussed in Rabbi Nehemiah’s name. Do not extrapolate this count to mixed groups with different evidentiary weights. -/
namespace Talmud.DisputedIdentificationOfTheKiller
open Catalog

def words : List String := ["משנה:", "עַד", "אֶחָד", "אוֹמֵר", "רָאִיתִי", "אֶת", "הַהוֹרֵג", "וְעַד", "אֶחָד", "אוֹמֵר", "לֹא", "רָאִיתִי", "אִשָּׁה", "אוֹמֶרֶת", "רָאִיתִי", "וְאִשָּׁה", "אוֹמֶרֶת", "לֹא", "רָאִיתִי", "הָיוּ", "עוֹרְפִין.", "עַד", "אֶחָד", "אוֹמֵר", "רָאִיתִי", "וּשְׁנַיִם", "אוֹמְרִים", "לֹא", "רָאִינוּ", "הָיוּ", "עוֹרְפִין.", "שְׁנַיִם", "אוֹמְרִים", "רְאִינוּ", "וְאֶחָד", "אוֹמֵר", "לָהֶן", "לֹא", "רְאִיתֶם", "לֹא", "הָיוּ", "עוֹרְפִין."]

def context9s7p2 : List String := ["הלכה:", "גִּידוּל", "בַּר", "בִּנְיָמִין", "בְּשֵׁם", "רַב.", "כָּל", "מָקוֹם", "שֶׁהִכְשִׁירוּ", "עֵדוּת", "הָאִשָּׁה", "בָאִישׁ.", "הָאִישׁ", "מַכְחִישׁ", "אֶת", "הָאִשָּׁה", "וְהָאִשָּׁה", "מַכְחֶשֶׁת", "אֶת", "הָאִישׁ.", "נִיתְנֵי.", "עֵד", "אוֹמֵר.", "רָאִיתִי", "אֶת", "הַהוֹרֵג.", "אִשָּׁה", "אָמְרָה.", "לֹא", "רְאִיתָהּ.", "אִשָּׁה", "אָמְרָה", "רָאִיתִי.", "וְעֵד", "אוֹמֵר.", "לֹא", "רְאִיתָהּ.", "כִּדְתַנֵּי", "בְשֵׁם", "רִבִּי", "נְחֶמְיָה.", "הוֹלְכִין", "אַחַר", "רוֹב", "הַדֵּיעוֹת.", "הֵיךְ", "עֲבִידָא.", "שְׁתַּיִם", "נָשִׁים", "וְאִישׁ", "אֶחָד", "עָשׂוּ", "אוֹתָן", "כִּשְׁנֵי", "עֵדִים", "וְעֵד", "אֶחָד.", "הָדָא", "דְּאַתְּ", "אָמַר", "בְאִשָּׁה", "וְנָשִׁים.", "אֲבָל", "אִם", "הָיוּ", "מֵאָה", "נָשִׁים", "וְעֵד", "אֶחָד", "כְּעֵד", "בְּעֵד", "אִינּוּן."]
def proceed (saw denied : Nat) := decide (saw ≤ denied)
def inPassage (p : Person) : Bool :=
  if p = «giddul-b-benjamin» then decide ((context9s7p2.drop 1).take 3 = ["גִּידוּל", "בַּר", "בִּנְיָמִין"]) else
  if p = «rav» then decide ((context9s7p2.drop 4).take 2 = ["בְּשֵׁם", "רַב."]) else
  if p = «rabbi-nehemiyah» then decide ((context9s7p2.drop 39).take 2 = ["רִבִּי", "נְחֶמְיָה."]) else
  false

theorem textualCase  :
    (inPassage «giddul-b-benjamin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 6 = ["עַד", "אֶחָד", "אוֹמֵר", "רָאִיתִי", "אֶת", "הַהוֹרֵג"] ∧
     (words.drop 12).take 9 = ["אִשָּׁה", "אוֹמֶרֶת", "רָאִיתִי", "וְאִשָּׁה", "אוֹמֶרֶת", "לֹא", "רָאִיתִי", "הָיוּ", "עוֹרְפִין."]) ∧
    (proceed 1 1 = true ∧ proceed 1 1 ≠ proceed 1 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 21).take 10 = ["עַד", "אֶחָד", "אוֹמֵר", "רָאִיתִי", "וּשְׁנַיִם", "אוֹמְרִים", "לֹא", "רָאִינוּ", "הָיוּ", "עוֹרְפִין."] ∧
     (words.drop 31).take 11 = ["שְׁנַיִם", "אוֹמְרִים", "רְאִינוּ", "וְאֶחָד", "אוֹמֵר", "לָהֶן", "לֹא", "רְאִיתֶם", "לֹא", "הָיוּ", "עוֹרְפִין."]) ∧
    (proceed 1 2 = true ∧ proceed 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisputedIdentificationOfTheKiller
