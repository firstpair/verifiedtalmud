import VerifiedTalmud.Catalog
/-! 7:1:8. In the comparison reported by Rabbi Abbahu in Rabbi Yoḥanan’s name, both certainty that the produce remains and genuine uncertainty call for tithing. The first input marks the doubtful case. With doubt explicitly included, the exemption is confined to the case where neither continuing presence nor uncertainty remains. -/
namespace Talmud.MissingBuyerAndRemainingProduce
open Catalog

def words : List String := ["תַּנִּי", "רִבִּי", "יוּדָה", "אוֹסֵר.", "מַה", "טַעְמָא", "דְּרִבִּי", "יוּדָה", "וְיֵשׁ", "אָדָם", "מַתְנֶה", "עַל", "דָּבָר", "שֶׁאֵינוֹ", "בִרְשׁוּתוֹ.", "מוֹדֶה", "רִבִּי", "יוּדָה", "שֶׁהוּא", "הוֹלֵךְ", "וְלוֹקֵחַ", "מִמָּקוֹם", "שֶׁלָּקַח", "זֶה", "וּמְעַשְּׂרָן.", "וְיֵשׁ", "אָדָם", "מַפְרִישׁ", "עַל", "דָּבָר", "שֶׁאֵינוֹ", "שֶׁלּוֹ.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "עָשׂוּ", "אוֹתוֹ", "כְּמוֹכֵר", "פֵּירוֹת", "טְבוּלִין", "לַחֲבֵירוֹ.", "כְּהָדָא", "דְתַנִּי", "הַמּוֹכֵר", "פֵּירוֹת", "טְבוּלִין", "לַחֲבֵירוֹ", "הֲרֵי", "זֶה", "רָץ", "אַחֲרָיו", "וּמְתַקְּנוֹ.", "לֹא", "מְצָאוֹ", "אִם", "יָדוּעַ", "שֶׁהַפֵּירוֹת", "קַיָימִין", "מְעַשֵּׂר", "עֲלֵיהֶן", "וְאִם", "לָאו", "אֵינוֹ", "צָרִיךְ", "לְעַשֵּׂר", "עֲלֵיהֶן.", "סָפֵק", "קַיָימִין", "סָפֵק", "אֵין", "קַיָימִין", "מְעַשֵּׂר", "עֲלֵיהֶן", "וְקוֹרֵא", "שֵׁם", "לְמַעְשְׂרוֹתֵיהֶם."]

def tithe (existsPossible knownPresent : Bool) := existsPossible || knownPresent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 32).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 6 = ["עָשׂוּ", "אוֹתוֹ", "כְּמוֹכֵר", "פֵּירוֹת", "טְבוּלִין", "לַחֲבֵירוֹ."] ∧
     (words.drop 56).take 6 = ["אִם", "יָדוּעַ", "שֶׁהַפֵּירוֹת", "קַיָימִין", "מְעַשֵּׂר", "עֲלֵיהֶן"] ∧
     (words.drop 68).take 7 = ["סָפֵק", "קַיָימִין", "סָפֵק", "אֵין", "קַיָימִין", "מְעַשֵּׂר", "עֲלֵיהֶן"]) ∧
    (tithe true false = tithe false true ∧ tithe p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d k : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 62).take 6 = ["וְאִם", "לָאו", "אֵינוֹ", "צָרִיךְ", "לְעַשֵּׂר", "עֲלֵיהֶן."] ∧
     (words.drop 68).take 7 = ["סָפֵק", "קַיָימִין", "סָפֵק", "אֵין", "קַיָימִין", "מְעַשֵּׂר", "עֲלֵיהֶן"]) ∧
    (tithe d k = false ↔ d = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases k <;> decide

end Talmud.MissingBuyerAndRemainingProduce
