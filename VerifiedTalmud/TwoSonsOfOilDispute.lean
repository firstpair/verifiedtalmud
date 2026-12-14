import VerifiedTalmud.Catalog
/-! 5:5:9. Each flag says whether that sage gave the first explanation. One gave each; the paragraph does not say who gave which. Reversing the two sages satisfies the wording equally. -/
namespace Talmud.TwoSonsOfOilDispute
open Catalog

def words : List String := ["רִבִּי", "יוֹדָה", "בַּר", "פָּזִי", "פָּתַח", "בָּהּ", "אָבוֹא", "בִּגְבוּרוֹת", "יי", "אֱלֹהִים.", "כְּתִיב", "אֵלֶּה", "שְׁנֵי", "בְּנֵי", "הַיִּצְהָר", "הָעוֹמְדִים", "עַל", "אָדוֹן", "כָּל", "הָאָרֶץ.", "רִבִּי", "אַבָּהוּ", "אָמַר", "אִתְפַּלְּגוּן", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "חַד", "אָמַר", "אֵילּוּ", "שֶׁהֵן", "בָּאִין", "בְּטִרוֹנִיָּא", "לִפְנֵי", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא.", "וְחָרָנָה", "אָמַר", "אֵילּוּ", "שֶׁהֵן", "בָּאִין", "מִכֹּחַ", "הַמִּצְוֹת", "וּמַעֲשִׂים", "טוֹבִים", "לִפְנֵי", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא."]

abbrev fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 0).take 4 = ["רִבִּי", "יוֹדָה", "בַּר", "פָּזִי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 20).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 27).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 30).take 6 = ["חַד", "אָמַר", "אֵילּוּ", "שֶׁהֵן", "בָּאִין", "בְּטִרוֹנִיָּא"] ∧
     (words.drop 40).take 7 = ["וְחָרָנָה", "אָמַר", "אֵילּוּ", "שֶׁהֵן", "בָּאִין", "מִכֹּחַ", "הַמִּצְוֹת"]) ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 7 = ["אִתְפַּלְּגוּן", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) ∧
    (fits a b = fits b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoSonsOfOilDispute
