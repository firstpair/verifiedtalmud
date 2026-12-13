import VerifiedTalmud.Catalog
/-! 1:4:2. Compare oil with no free room and nuts with room between them. In a model counting only additions beyond available space, the displaced amounts differ exactly for a positive addition with some room between the nuts. The contrast is complete for a positive addition no larger than the gaps. The calculation idealizes the two illustrations and makes no estimate of actual capacity. -/
namespace Talmud.EliezerAndYehoshuaOnTheTwoFullBarrels
open Catalog

def words : List String := ["הלכה:", "אֵילּוּ", "מֵהֲלָכוֹת", "שֶׁאָמְרוּ", "בַעֲלִיַית", "חֲנַנְיָה", "בֶן", "חִזְקִיָּה", "בֶן", "גָּרוֹן", "כְּשֶׁעָלוּ", "לְבַקְּרוֹ", "כול׳.", "אוֹתוֹ", "הַיּוֹם", "הָיָה", "קָשֶׁה", "לְיִשְׂרָאֵל", "כַּיּוֹם", "שֶׁנַּעֲשֶׂה", "בוֹ", "הָעֶגֶל.", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר.", "בּוֹ", "בַיּוֹם", "גָּדְשׁוּ", "אֶת", "הַסְּאָה.", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר.", "בּוֹ", "בַיּוֹם", "מָחֲקוּ", "אוֹתָהּ.", "אָמַר", "לוֹ", "רִבִּי", "לִיעֶזֶר.", "אִילּוּ", "הָיְתָה", "חֲסֵירָה", "וּמִילְאוּהָ.", "יְאוּת.", "לְחָבִית", "שֶׁהִיא", "מְלֵיאָה", "אֱגוֹזִין.", "כָּל", "מַה", "שֶׁאַתָּה", "נוֹתֵן", "לְתוֹכָהּ", "שׁוּמְשְׁמִין", "הִיא", "מְחַזֶּקֶת.", "אָמַר", "לוֹ", "רִבִּי", "יְהוֹשֻׁעַ.", "אִילּוּ", "הָיְתָה", "מְלֵיאָה", "וְחִיסְּרוּהָ.", "יְאוּת.", "לְחָבִית", "שֶׁהָיְתָה", "מְלֵיאָה", "שֶׁמֶן.", "כָּל", "מַה", "שֶׁאַתָּה", "נוֹתֵן", "לְתוֹכָהּ", "מַיִם", "הִיא", "מְפַזֶּרֶת", "אֶת", "הְשֶּׁמֶן."]

def displaced (room added : Nat) := added - room

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 22).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 30).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  if p = «hananyah-b-hizkiyah-b-garon» then decide ((words.drop 5).take 5 = ["חֲנַנְיָה", "בֶן", "חִזְקִיָּה", "בֶן", "גָּרוֹן"]) else
  false

theorem textualCase (r a : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «hananyah-b-hizkiyah-b-garon» = true ∧
     (words.drop 46).take 4 = ["לְחָבִית", "שֶׁהִיא", "מְלֵיאָה", "אֱגוֹזִין."] ∧
     (words.drop 50).take 8 = ["כָּל", "מַה", "שֶׁאַתָּה", "נוֹתֵן", "לְתוֹכָהּ", "שׁוּמְשְׁמִין", "הִיא", "מְחַזֶּקֶת."] ∧
     (words.drop 67).take 4 = ["לְחָבִית", "שֶׁהָיְתָה", "מְלֵיאָה", "שֶׁמֶן."]) ∧
    (displaced r a ≠ displaced 0 a ↔ 0 < r ∧ 0 < a) := by
  refine ⟨by decide, ?_⟩
  unfold displaced
  omega

theorem consequence (r a : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «hananyah-b-hizkiyah-b-garon» = true ∧
     (words.drop 27).take 3 = ["גָּדְשׁוּ", "אֶת", "הַסְּאָה."] ∧
     (words.drop 35).take 2 = ["מָחֲקוּ", "אוֹתָהּ."] ∧
     (words.drop 71).take 10 = ["כָּל", "מַה", "שֶׁאַתָּה", "נוֹתֵן", "לְתוֹכָהּ", "מַיִם", "הִיא", "מְפַזֶּרֶת", "אֶת", "הְשֶּׁמֶן."]) ∧
    (displaced r a = 0 ∧ displaced 0 a = a ∧ 0 < a ↔ 0 < a ∧ a ≤ r) := by
  refine ⟨by decide, ?_⟩
  unfold displaced
  omega

end Talmud.EliezerAndYehoshuaOnTheTwoFullBarrels
