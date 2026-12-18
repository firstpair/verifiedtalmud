import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 12:1:11. Zeira shows a fastening secure for walking and Ḥanania son of Hillel requires release with one hand.
MODEL: Use an ordered fastening scale with assumed minimum walking security and maximum one-handed release. No physical thresholds are supplied.
-/
namespace Talmud.ShoeTieRequirements
open Catalog

def test (v : Person) (low high tension : Nat) := v=«rav-zera» ∧ low≤tension ∨ v=«rebbi-hananiah-b-rebbi-hillel» ∧ tension≤high

def attribution11 : List String := ["רִבִּי", "זְעִירָא", "מְחַוֵּי", "לְרִבִּי", "בָּא", "בַּר", "יִצְחָק.", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "קוֹשְׁרוֹ", "כְּדֵי", "שֶׁיְּהֵא", "יָכוֹל", "לְהַלֵּךְ", "בּוֹ", "מֵאֵילָיו.", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "בְּרֵיהּ", "דְּרִבִּי", "הִילֵּל.", "עוֹנְבוֹ", "כְּדֵי", "שֶׁיָּכוֹל", "לְהַתִּירוֹ", "בְּאַחַת", "מִיָּדָיו.", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "מַּתָּרָתָן", "בְּיָמִין", "וְתוֹפְסָתָן", "בִּשְׂמֹאל", "וְשׁוֹמֶטֶת", "עֵקֶב", "בְּיָמִין", "וְגוֹרְרָתָן", "בְּיָמִין.", "כְּדֵי", "שֶׁתְּהֵא", "חֲלִיצָה", "וְהַתָּרָה", "בְּיָמִין."]

def participant (p : Person) : Bool :=
  if p = «abba-bar-isaac-shoe» then decide ((attribution11.drop 3).take 4 = ["לְרִבִּי", "בָּא", "בַּר", "יִצְחָק."]) else
  if p = «rebbi-hillel» then decide ((attribution11.drop 24).take 2 = ["דְּרִבִּי", "הִילֵּל."]) else
  false

theorem criterion (l h : Nat) :
    (participant «abba-bar-isaac-shoe» = true ∧
     participant «rebbi-hillel» = true) ∧
    ((∃ t, test «rav-zera» l h t ∧ test «rebbi-hananiah-b-rebbi-hillel» l h t) ↔ l≤h) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨t,a,b⟩
    simp [test,«rav-zera»,«rebbi-hananiah-b-rebbi-hillel»] at * <;> omega
  · intro k
    exact ⟨l, by simp [test,«rav-zera»,«rebbi-hananiah-b-rebbi-hillel»], by simp [test,«rav-zera»,«rebbi-hananiah-b-rebbi-hillel»,k]⟩

theorem boundary (l h t k : Nat) (_h : test «rav-zera» l h t) (_j : test «rebbi-hananiah-b-rebbi-hillel» l h t) :
    (participant «abba-bar-isaac-shoe» = true ∧
     participant «rebbi-hillel» = true) ∧
    (test «rav-zera» l h (t-k) ∧ test «rebbi-hananiah-b-rebbi-hillel» l h (t+k) ↔ (t-k≥l ∧ k≤h-t)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-zera»,«rebbi-hananiah-b-rebbi-hillel»] at * <;> grind

end Talmud.ShoeTieRequirements
