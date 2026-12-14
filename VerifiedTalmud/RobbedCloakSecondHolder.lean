import VerifiedTalmud.Catalog
/-! 10:1:4–5. A true flag marks the second holder of the robbed cloak. Count his own garment and the one he received. -/
namespace Talmud.RobbedCloakSecondHolder
open Catalog

def paragraph4 : List String := ["גָּזַל", "טַלִּית", "וּנְתָנָהּ", "לְאַחֵר.", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "חִיָיה", "אָמַר.", "מוֹצִיאִין", "מֵרִאשׁוֹן", "וְלֹא", "מִשֵּׁינִי.", "רִבִּי", "יוֹחָנָן", "אָמַר", "בְּשֵׁם", "רִבִּי", "יַנַּאי.", "מוֹצִיאִין", "אַף", "מִן", "הַשֵּׁינִי.", "רִבִּי", "בָּא", "בַּר", "מָמָל", "אָמַר.", "אַף", "רִבִּי", "חִיָיה", "כְדַעְתֵּיהּ.", "דְּרִבִּי", "חִיָיה", "אָמַר.", "מוֹצִיאִין", "אַף", "מִשֵּׁינִי."]
def paragraph5 : List String := ["נִתְחַלְּפוּ", "כֵלָיו", "בְּבֵית", "הָאוּמָּן", "יִשְׁתַּמֵּשׁ", "בָּהֶן", "וְיֵצֵא", "וִיבַקֵּשׁ", "אֶת", "שֶׁלּוֹ.", "בְּבֵית", "הָאֶבֶל", "אוֹ", "בְּבֵית", "הַמִּשְׁתֶּה", "אַל", "יִשְׁתַּמֵּשׁ", "בָּהֶן", "אֶלָּא", "יֵצֵא", "וִיבַקֵּשׁ", "אֶת", "שֶׁלּוֹ.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "חָנָה.", "לֹא", "הֲוָה", "רִבִּי", "חִיָיה", "חֲבִיבִי", "פָּתַר", "לָהּ", "אֶלָּא", "כְגוֹן", "הָדֵין", "בַּר", "קוֹרָא.", "שֶׁכָּל", "הַנּוֹטֵל", "מֵאֶצְלוֹ", "נוֹטֵל", "בִּרְשׁוּת", "וְכָל", "הַמֵּנִיחַ", "אֶצְלוֹ", "מֵנִיחַ", "בִּרְשׁוּת."]

def words : List String := paragraph4 ++ paragraph5
abbrev hiyyaReported (second : Bool) := !second
abbrev yannai (_second : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 1 = ["לָעְזָר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 7).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 19).take 1 = ["יַנַּאי."]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 25).take 3 = ["בָּא", "בַּר", "מָמָל"]) else
  if p = «rabbah-b-hanah» then decide ((words.drop 64).take 3 = ["בָּא", "בַּר", "חָנָה."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbah-b-hanah» = true ∧
     (words.drop 10).take 4 = ["מוֹצִיאִין", "מֵרִאשׁוֹן", "וְלֹא", "מִשֵּׁינִי."] ∧
     (words.drop 20).take 4 = ["מוֹצִיאִין", "אַף", "מִן", "הַשֵּׁינִי."]) ∧
    (hiyyaReported s ≠ yannai s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o r : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbah-b-hanah» = true ∧
     (words.drop 39).take 6 = ["נִתְחַלְּפוּ", "כֵלָיו", "בְּבֵית", "הָאוּמָּן", "יִשְׁתַּמֵּשׁ", "בָּהֶן"]) ∧
    (o = 1 → r = 1 → o + r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RobbedCloakSecondHolder
