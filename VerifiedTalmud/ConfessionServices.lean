import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:7:8. Confession in each earlier service does not discharge the later service.
MODEL: Count evening through closing prayer as five separate stations. Track repetitions at one station and the number of distinct other stations covered, omitting the separate discussion of the eve.
-/
namespace Talmud.ConfessionServices
open Catalog

def test (r o : Nat) := 0<r ∧ o≤4 ∧ o+1=5

def attribution8 : List String := ["מִצְוַת", "הַוִּידּוּי", "עֶרֶב", "יוֹם", "הַכִּיפּוּרִים", "עִֻם", "חֲשֵׁיכָה", "עַד", "שֶׁלֹּא", "נִשְׁתַּקַּע", "בְּמַאֲכָל", "וּבְמִשְׁתֶּה.", "אַף", "עַל", "פִּי", "שֶׁנִּתְוַדֶּה", "בְּעַרְבִית", "צָרִיךְ", "לְהִתְוַדּוֹת", "בְּשַׁחֲרִית.", "אַף", "עַל", "פִּי", "שֶׁנִּתְוַדֶּה", "בְּשַׁחֲרִית", "צָרִיךְ", "לְהִתְוַדּוֹת", "בְּמוּסָף.", "אַף", "עַל", "פִּי", "שֶׁנִּתְוַדֶּה", "בְּמוּסָף", "צָרִיךְ", "לְהִתְוַדּוֹת", "בְּמִנְחָה.", "אַף", "עַל", "פִּי", "שֶׁנִּתְוַדֶּה", "בְּמִנְחָה", "צָרִיךְ", "לְהִתְוַדּוֹת", "בִּנְעִילָה.", "שֶׁכָּל", "הַיּוֹם", "כָּשֵׁר", "לְוִידּוּי.", "כֵּיצַד", "הוּא", "מִתְוַדֶּה.", "רִבִּי", "בֶּרֶכְיָה", "בְשֵׁם", "רִבִּי", "בָּא", "בַּר", "בִּינָה.", "רִבּוֹנִי.", "חַטָאתִי", "וּמוֹרַע", "עָשִׂיתִי.", "וּבְדַעַת", "רָעָה", "הָיִיתִי", "עוֹמֵד.", "וּבְדֶרֶךְ", "רְחוֹקָה", "הָיִיתִי", "מְהַלֵּךְ.", "וּכְשֵׁם", "שֶׁעָשִׂיתִי", "אֵינִי", "עוֹשֶׂה.", "יְהֵי", "רָצוֹן", "מִלְּפָנֶיךְ", "יּיּ", "אֱלֹהָיי", "[שֶׁתְּכַפֵּר", "לִי", "עַל", "כָּל", "פְּשָׁעַי]", "שֶׁתִּמְחֹוֹל", "לִי", "עַל", "כָּל", "עֲוֹנוֹתַיי.", "וְתִסְלַח", "וְתִמְחוֹל", "לִי", "עַל", "כָּל", "חַטָּאוֹתַיי."]

def participant (p : Person) : Bool :=
  if p = «rabbi-berekhyah» then decide ((attribution8.drop 51).take 2 = ["רִבִּי", "בֶּרֶכְיָה"]) else
  if p = «rebbi-abba-b-bina» then decide ((attribution8.drop 54).take 4 = ["רִבִּי", "בָּא", "בַּר", "בִּינָה."]) else
  false

theorem criterion (r o : Nat) (h : 0<r) (k : o≤4) :
    (participant «rabbi-berekhyah» = true ∧
     participant «rebbi-abba-b-bina» = true) ∧
    (5≤r+o ∧ ¬test r o ↔ o<4 ∧ 5-o≤r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (r o : Nat) (h : 0<r) (k : o≤4) :
    (participant «rabbi-berekhyah» = true ∧
     participant «rebbi-abba-b-bina» = true) ∧
    (test r (o+1) ∧ ¬test (r+1) o ↔ o=3) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ConfessionServices
