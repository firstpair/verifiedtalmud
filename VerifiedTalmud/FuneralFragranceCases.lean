import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:6:7. Rabbi Yose ben Hanina distinguishes the placement of lamp and spices in front from their position above the bier.
MODEL: Use exclusive positions for each and test eligibility for separate blessings on this ground alone.
-/
namespace Talmud.FuneralFragranceCases
open Catalog

def test (v : Person) (l a : Prop) := v=«rabbi-yose-b-chanina» ∧ (l ∧ a)

def attribution7 : List String := ["וְלֹא", "עַל", "הַנֵּר", "וְהַבְּשָׂמִים", "שֶׁל", "מֵתִים.", "רִבִּי", "חִזְקִיָּה", "וְרִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְּשֵׁם", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "חֲנִינָא", "הֲדָא", "דְּאַתְּ", "אָמַר", "בִּנְתוּנִין", "לְמַעֲלָה", "מִמִּיטָּתוֹ", "שֶׁל", "מֵת.", "אֲבָל", "אִם", "הָיוּ", "נְתוּנִין", "לִפְנֵי", "מִיטָּתוֹ", "שֶׁל", "מֵת", "מְבָרְכִין.", "אֲנִי", "אוֹמֵר", "לִכְבוֹד", "הַחַיִים", "הֵן", "עֲשׂוּיִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((attribution7.drop 6).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution7.drop 8).take 4 = ["וְרִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  false

theorem criterion (l a : Prop) :
    (participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-yaakov-b-acha» = true) ∧
    (¬test «rabbi-yose-b-chanina» l a ∧ ¬test «rabbi-yose-b-chanina» (¬l) (¬a) ↔ (l ↔ ¬a)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (l a : Prop) :
    (participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-yaakov-b-acha» = true) ∧
    (¬test «rabbi-yose-b-chanina» l a ∧ test «rabbi-yose-b-chanina» True a ↔ ¬l ∧ a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.FuneralFragranceCases
