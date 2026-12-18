import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DiscoveryAtAltar
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:1:7.
MODELING: Keep the dilemma transmitted by Jacob ben Zavdi open. Distinguish treating the discovery as death from treating sentencing as having occurred without a High Priest. -/

def dilemma (p : Person) (death : Prop) (absence : Prop) (release : Prop) := p=«rabbi-yaakov-b-zavdi» ∧ (death ∨ absence) ∧ (death → release) ∧ (absence → ¬release)

def attribution7 : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "בְשֵׁם", "רִבִּי", "יִצְחָק", "שָׁאַל", "הָיָה", "עוֹמֵד", "וּמַקְרִיב", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ", "וְנוֹדַע", "לוֹ", "שֶׁהוּא", "בֶּן", "גְּרוּשָׁה", "אוֹ", "בֶן", "חֲלוּצָה", "מַה", "אַתְּ", "עֲבַד", "לֵיהּ.", "כְּמִי", "שֶׁהוּא", "מֵת", "וְיַחֲזוֹר", "הָרוֹצֵחַ", "לִמְקוֹמוֹ.", "אוֹ", "כְּמִי", "שֶׁנִּגְמַר", "דִּינוֹ", "בְּלֹא", "כֹהֵן", "גָּדוֹל", "וְאֵינוֹ", "יוֹצֵא", "מִשָּׁם", "לְעוֹלָם."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((attribution7.drop 4).take 3 = ["בְשֵׁם", "רִבִּי", "יִצְחָק"]) else
  false

theorem branchesExclude (death : Prop) (absence : Prop) (release : Prop) : (participant «rabbi-yitzhak» = true) ∧
    (dilemma «rabbi-yaakov-b-zavdi» death absence release → ¬(death ∧ absence)) := by
  refine ⟨by decide, ?_⟩
  unfold dilemma at *
  grind

theorem whatAVerdictWouldDecide (death : Prop) (absence : Prop) (release : Prop) : (participant «rabbi-yitzhak» = true) ∧
    (dilemma «rabbi-yaakov-b-zavdi» death absence release → (release ↔ death ∧ ¬absence)) := by
  refine ⟨by decide, ?_⟩
  unfold dilemma at *
  grind

end Talmud.DiscoveryAtAltar
