import VerifiedTalmud.Catalog
/-! 5:2:16. The prayer names six workdays. Adding the Sabbath is an assumption from outside the wording. Let u be the number already held in the manner of their growth. -/
namespace Talmud.WeekdaysAndFourSpecies
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "רִבִּי", "זְעִירָא", "בְּשֵׁם", "רַב", "חִיָיא", "בַּר", "אַשִּׁי", "צָרִיךְ", "לוֹמַר", "הָחֵל", "עָלֵינוּ", "אֶת", "הַיָּמִים", "שֵׁשֶׁת", "יְמֵי", "הַמַּעֲשֵׂה", "הַבָּאִים", "לִקְרָאתֵינוּ", "לְשָׁלוֹם.", "רִבִּי", "אַבָּא", "מוֹסִיף", "וְהַשְׁמִיעֵנוּ", "בָּהֶן", "שָׂשׂוֹן", "וְשִׂמְחָה.", "רִבִּי", "חִזְקִיָּה", "בְּשֵׁם", "רִבִּי", "יִרְמְיָה", "הֲבִינֵנוּ", "וְלַמְּדֵינוּ.", "רִבִּי", "חִזְקִיָּה", "בְּשֵׁם", "רִבִּי", "יִרְמְיָה", "הָעוֹנִין", "אָמֵן", "צְרִיכִין", "לִיתֵּן", "עֵינֵיהֶן", "בַּכּוֹס", "וְעֵינֵיהֶן", "בַּנֵּר.", "רִבִּי", "חִזְקִיָּה", "בְּשֵׁם", "רִבִּי", "יִרְמְיָה", "אַרְבַּעַת", "מִינִין", "שֶׁבְּלוּלָב", "נִיטָּלִין", "דֶּרֶךְ", "גִּידוּלֵיהֶן."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 1 = ["יִרְמְיָה"]) else
  if p = «rav-zera» then decide ((words.drop 3).take 1 = ["זְעִירָא"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 6).take 3 = ["חִיָיא", "בַּר", "אַשִּׁי"]) else
  if p = «rabbi-abba» then decide ((words.drop 21).take 3 = ["רִבִּי", "אַבָּא", "מוֹסִיף"]) else
  if p = «rabbi-hizkiyah» then decide ((words.drop 29).take 1 = ["חִזְקִיָּה"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 15).take 6 = ["שֵׁשֶׁת", "יְמֵי", "הַמַּעֲשֵׂה", "הַבָּאִים", "לִקְרָאתֵינוּ", "לְשָׁלוֹם."]) ∧
    (w = 6 → w + 1 = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n u : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 53).take 6 = ["אַרְבַּעַת", "מִינִין", "שֶׁבְּלוּלָב", "נִיטָּלִין", "דֶּרֶךְ", "גִּידוּלֵיהֶן."]) ∧
    (n = 4 → u ≤ n → (n - u) + u = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WeekdaysAndFourSpecies
