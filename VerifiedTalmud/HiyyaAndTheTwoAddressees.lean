import VerifiedTalmud.Catalog
/-! 1:5:2. For the two reported interpretations the addressee uniquely identifies the teacher. No other teacher is assigned an interpretation by the model. Both teachers interpret the same verse. A single context-free answer for that verse cannot agree with both reported readings. -/
namespace Talmud.HiyyaAndTheTwoAddressees
open Catalog

def words : List String := ["הלכה:", "אִם", "אָמְרָה.", "טְמֵיאָה", "אֲנִי.", "שׁוֹבֶרֶת", "כְּתוּבָּתָהּ", "וְיוֹצְאָה", "כול׳.", "כְּתִיב", "וְהֶעֱמִיד", "הַכֹּהֵן", "אֶת", "הָאִשָּׁה", "לִפְנֵי", "יי.", "זֶה", "שַׁעַר", "נִיקָנוֹר.", "כָּל", "מָקוֹם", "שֶׁנֶּאֱמַר", "לִפְנֵי", "יי", "זֶה", "שַׁעַר", "נִיקָנוֹר.", "כְּתִיב", "אִם", "יֶחֱטָא", "אִישׁ", "לְאִישׁ", "וגו׳.", "רִבִּי", "חִיָיה", "בַּר", "בָּא", "וְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "רִבִּי", "חִיָיה", "בַּר", "בָּא", "פָּתַר", "קִרְיָיה", "בַּבּוֹעֵל.", "וְרִבִּי", "יְהוּשֻׁעַ", "בֶּן", "לֵוִי", "פָּתַר", "קִרְיָיה", "בָּאִשָּׁה.", "רִבִּי", "חִיָיה", "בַּר", "בָּא", "פָּתַר", "קִרְיָיה", "בַּבּוֹעֵל.", "הָהֵין", "זָן", "וּמְפַרְנֵס", "וְאַתְּ", "אָתִי", "עַל", "דַּעְתָּךְ.", "וְרִבִּי", "יְהוּשֻׁעַ", "בֶּן", "לֵוִי", "פָּתַר", "קִרְיָיה", "בָּאִשָּׁה.", "הָהֵין", "זָן", "וּמְפַרְנֵס", "וְאַתְּ", "תָּלִית", "עֵינַיִם", "עַל", "חוֹרָן."]

inductive Addressee where
 | man | woman
 deriving DecidableEq
def reads (t : Person) : Option Addressee := if t = «rabbi-chiyya-b-abba» then some .man else if t = «rabbi-yehoshua-b-levi» then some .woman else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 33).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 37).take 4 = ["וְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false

theorem textualCase (t : Person) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 28).take 4 = ["אִם", "יֶחֱטָא", "אִישׁ", "לְאִישׁ"] ∧
     (words.drop 41).take 7 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא", "פָּתַר", "קִרְיָיה", "בַּבּוֹעֵל."] ∧
     (words.drop 48).take 7 = ["וְרִבִּי", "יְהוּשֻׁעַ", "בֶּן", "לֵוִי", "פָּתַר", "קִרְיָיה", "בָּאִשָּׁה."]) ∧
    ((reads t = some .man ↔ t = «rabbi-chiyya-b-abba») ∧ (reads t = some .woman ↔ t = «rabbi-yehoshua-b-levi»)) := by
  refine ⟨by decide, ?_⟩
  by_cases h : t = «rabbi-chiyya-b-abba»
  · subst t; decide
  · by_cases g : t = «rabbi-yehoshua-b-levi»
    · subst t; decide
    · simp [reads,h,g]

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 41).take 7 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא", "פָּתַר", "קִרְיָיה", "בַּבּוֹעֵל."] ∧
     (words.drop 48).take 7 = ["וְרִבִּי", "יְהוּשֻׁעַ", "בֶּן", "לֵוִי", "פָּתַר", "קִרְיָיה", "בָּאִשָּׁה."]) ∧
    (¬ ∃ x, reads «rabbi-chiyya-b-abba» = some x ∧ reads «rabbi-yehoshua-b-levi» = some x) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x,a,b⟩; have h := a.trans b.symm; contradiction

end Talmud.HiyyaAndTheTwoAddressees
