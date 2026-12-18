import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 3:4:9. Rav Huna contrasts personal leniency with severity toward others.
MODEL: In like cases, order degrees of stringency numerically and test a strict disparity only.
-/
namespace Talmud.AsymmetricStandards
open Catalog

def test (v : Person) (s o : Nat) := v=«rav-huna» ∧ (s<o)

def attribution9 : List String := ["רָשָׁע", "עָרוּם.", "רִבִּי", "זְרִיקָן", "בְשֵׁם", "רַב", "הוּנָא.", "זֶה", "שֶׁהוּא", "מוֹרֶה", "קַלּוֹת", "עַל", "עַצְמוֹ", "וַחֲמוּרוֹת", "לָאַחֵרִים.", "וַאַתְיָיא", "כְּהָדָא", "דְתַנֵּי.", "כָּל", "הָרוֹצֶה", "לְהַחֲמִיר", "עַל", "עַצְמוֹ", "וְלִנְהוֹג", "כְּחוּמְרֵי", "בֵית", "שַׁמַּי", "וּכְחוּמְרֵי", "בֵית", "הִלֵּל", "עַל", "זֶה", "נֶאֱמַר", "וְהַכְּסִיל", "בַּחוֹשֶׁךְ", "הוֹלֵךְ.", "כְּקוּלֵּי", "אֵילּוּ", "וּכְקוּלֵּי", "אֵילּוּ", "נִקְרָא", "רָשָׁע.", "אֶלָּא", "אוֹ", "כְדִבְרֵי", "בֵית", "שַׁמַּי", "כְקוּלֵּיהֶן", "וּכְחוּמְרֵיהֶן", "אוֹ", "כְדִבְרֵי", "בֵית", "הִלֵּל", "כְקוּלֵּיהֶן", "וּכְחוּמְרֵיהֶן.", "הָדָא", "דְתֵימַר.", "עַד", "שֶׁלֹּא", "יָצָאת", "בַּת", "קוֹל.", "אֲבָל", "מִשֶׁיָּצָאת", "בַּת", "קוֹל", "לְעוֹלָם", "הֲלָכָה", "כְבֵית", "הִלֵּל.", "וְכָל", "הָעוֹבֵר", "עַל", "דִּבְרֵי", "בֵית", "הִלֵּל", "חַיָיב", "מִיתָה.", "תַּנֵּי", "יָצָאת", "בַּת", "קוֹל", "וְאָמְרָה.", "אֵילּוּ", "וְאֵילּוּ", "דִבְרֵי", "אֱלֹהִים", "חַיִים", "הֵן.", "אֲבָל", "הֲלָכָה", "כְבֵית", "הִלֵּל", "לְעוֹלָם.", "וְאֵיכָן", "יָצָאת", "בַּת", "קוֹל.", "רַב", "בֵּיבַי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "בְּיַבְנֶה", "יָצָאת", "בַּת", "קוֹל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((attribution9.drop 2).take 2 = ["רִבִּי", "זְרִיקָן"]) else
  if p = «shammai» then decide ((attribution9.drop 25).take 3 = ["בֵית", "שַׁמַּי", "וּכְחוּמְרֵי"]) else
  if p = «hillel» then decide ((attribution9.drop 28).take 3 = ["בֵית", "הִלֵּל", "עַל"]) else
  if p = «rav-bivi» then decide ((attribution9.drop 98).take 2 = ["רַב", "בֵּיבַי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution9.drop 101).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem criterion (s o t : Nat) (h : test «rav-huna» s o) (q : test «rav-huna» o t) :
    (participant «rabbi-zerika» = true ∧
     participant «shammai» = true ∧
     participant «hillel» = true ∧
     participant «rav-bivi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (test «rav-huna» s t ∧ s+2≤t) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (s o : Nat) :
    (participant «rabbi-zerika» = true ∧
     participant «shammai» = true ∧
     participant «hillel» = true ∧
     participant «rav-bivi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬test «rav-huna» s o ∧ ¬test «rav-huna» o s ↔ s=o) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.AsymmetricStandards
