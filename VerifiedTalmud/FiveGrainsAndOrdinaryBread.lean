import VerifiedTalmud.Catalog
/-! 1:2:3. Within the discussion of Rabbi Yoḥanan’s formulation, the two ordinary-language readings differ only on the remaining members of the five grains. Every grain called bread by the narrower reading is also included locally. A grain outside the five remains excluded under either reading. -/
namespace Talmud.FiveGrainsAndOrdinaryBread
open Catalog

def words : List String := ["הָא", "הַנּוֹדֵר", "מִן", "הַפַּת", "וּמִן", "הַתְּבוּאָה", "אָסוּר", "בַּכֹּל", "כְּרַבָּנָן.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "כֵּינִי", "מַתְנִיתָא", "הַנּוֹדֵר", "מִן", "הַדָּגָן", "אֵינוֹ", "אָסוּר", "אֶלָּא", "מֵהֶם.", "מַה", "נָן", "קַיָימִין", "אִם", "בְּאוֹמֵר", "פַּת", "תּוֹרָה", "מֵעַתָּה", "אַף", "הָאוֹמֵר", "תְּבוּאָה", "תוֹרָה", "יְהֵא", "אָסוּר", "בַּכֹּל", "דִּכְתִיב", "וּתְבוּאַת", "הַכָּרֶם.", "אִי", "בְּאוֹמֵר", "פַּת", "סְתָם", "אֵין", "לָךְ", "קָרוּי", "פַּת", "סְתָם", "אֶלָּא", "חִיטִּין", "וּשְׂעוֹרִין", "בִּלְבַד.", "אָמַר", "רִבִּי", "יוֹסָה", "קִיַימְתִּיהָ", "בְּמָקוֹם", "שֶׁאוֹכְלִין", "פַּת", "כֹּל.", "אֵין", "לָךְ", "קָרוּי", "פַּת", "סְתָם", "אֶלָּא", "חֲמֶשֶׁת", "הַמִּינִין", "בִּלְבַד."]

inductive Grain where | wheat | barley | otherOfFive | outside deriving DecidableEq
def ordinary (g : Grain) := decide (g = .wheat ∨ g = .barley)
def localUsage (g : Grain) := decide (g ≠ .outside)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 9).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (g : Grain) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 9 = ["אֵין", "לָךְ", "קָרוּי", "פַּת", "סְתָם", "אֶלָּא", "חִיטִּין", "וּשְׂעוֹרִין", "בִּלְבַד."] ∧
     (words.drop 62).take 9 = ["אֵין", "לָךְ", "קָרוּי", "פַּת", "סְתָם", "אֶלָּא", "חֲמֶשֶׁת", "הַמִּינִין", "בִּלְבַד."]) ∧
    (ordinary g ≠ localUsage g ↔ g = .otherOfFive) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Grain) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 57).take 5 = ["קִיַימְתִּיהָ", "בְּמָקוֹם", "שֶׁאוֹכְלִין", "פַּת", "כֹּל."] ∧
     (words.drop 62).take 9 = ["אֵין", "לָךְ", "קָרוּי", "פַּת", "סְתָם", "אֶלָּא", "חֲמֶשֶׁת", "הַמִּינִין", "בִּלְבַד."]) ∧
    ((ordinary g = true → localUsage g = true) ∧ (localUsage g = false ↔ g = .outside)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FiveGrainsAndOrdinaryBread
