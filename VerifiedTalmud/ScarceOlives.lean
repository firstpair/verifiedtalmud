import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Jerusalem Peah 7:1:1,3. Model pairs and triples of olives.
The later explanation limits Rabbi Yose’s exception to the period of
scarcity associated with Hadrian. No general economic inference. -/
namespace Talmud.ScarceOlives
open Catalog

def ordinary (n : Nat) (distinct : Prop) := n = 2 ∧ ¬distinct
def limited (p : Person) (scarce : Prop) (n : Nat) (distinct : Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ ordinary n distinct ∧ ¬scarce
def era (p : Person) (scarce : Prop) := p = «hadrian» ∧ scarce
def attribution3 : List String := ["רִבִי", "יִרְמְיָה", "בְּעִי", "הָיָה", "מְסוּיָים", "בְּדַעְתּוֹ", "כְּמִי", "שֶׁהוּא", "מְסוּיָים.", "הָיָה", "עוֹמֵד", "בְּצֵל", "הַדֶּקֶל", "הַדֶּקֶל", "מְסַיְימוֹ", "הָיוּ", "שְׁנֵיהֶן", "נְטוּפָה", "זֶה", "מְסַַיֵים", "אֶת", "זֶה", "וְזֶה", "מְסַיֵים", "אֶת", "זֶה.", "הָיְתָה", "כָל", "שָׂדֵהוּ", "נְטוּפָה", "נִישְׁמְעִינָהּ", "מִן", "הָדָא", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "אֵין", "שִׁכְחָה", "לַזֵּיתִים.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בַּר", "יָקִים", "לֹא", "אָמַר", "רִבִּי", "יוֹסֵי", "אֶלָּא", "בָרִאשׁוֹנָה", "שֶׁלֹּא", "הָיוּ", "הַזֵּתִים", "מְצוּיִין", "שֶׁבָּא", "אַדְרִיָינוּס", "הָרָשָׁע", "וְהֶחֱרִיב", "אֶת", "כָּל", "הָאָרֶץ.", "אֲבָל", "עַכְשָׁיו", "שֶׁהַזֵּיתִים", "מְצוּיִין", "יֵשׁ", "לָהֶן", "שִׁכְחָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((attribution3.drop 0).take 3 = ["רִבִי", "יִרְמְיָה", "בְּעִי"]) else
  if p = «rebbi-simeon-b-yaqim» then decide ((attribution3.drop 40).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בַּר", "יָקִים"]) else
  if p = «hadrian» then decide ((attribution3.drop 55).take 1 = ["אַדְרִיָינוּס"]) else
  false

theorem lost (n : Nat) (d s : Prop) :
    (participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-simeon-b-yaqim» = true ∧
     participant «hadrian» = true) ∧
    (ordinary n d ∧ ¬limited «rabbi-yose-b-chalafta» s n d ↔ n=2 ∧ ¬d ∧ s) := by
  refine ⟨by decide, ?_⟩
  unfold limited ordinary
  grind
theorem earlier (s : Prop) (h : era «hadrian» s) (n : Nat) (d : Prop) :
    (participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-simeon-b-yaqim» = true) ∧
    (¬limited «rabbi-yose-b-chalafta» s n d) :=
  ⟨by decide, fun a => a.2.2 h.2⟩
theorem change (s : Prop) : (participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-simeon-b-yaqim» = true ∧
     participant «hadrian» = true) ∧
    (limited «rabbi-yose-b-chalafta» s 2 False ↔ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [limited,ordinary]
theorem triple (s d : Prop) : (participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-simeon-b-yaqim» = true ∧
     participant «hadrian» = true) ∧
    (¬limited «rabbi-yose-b-chalafta» s 3 d) := by
  refine ⟨by decide, ?_⟩
  simp [limited,ordinary]

end Talmud.ScarceOlives
