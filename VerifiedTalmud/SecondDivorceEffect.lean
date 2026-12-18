import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 10:1:6. The reading based on Rabbi Akiva is tested against Rabbi Ila’s account tying the child’s status to the outstanding divorce.
MODEL: Compare the attributed restrictive classifications for the first husband in this case before and after the second divorce, without treating them as general lineage rules.
-/
namespace Talmud.SecondDivorceEffect
open Catalog

def test (v : Person) (d g : Prop) := v=«rabbi-akiva» ∧ g ∨ v=«rabbi-ila-jerusalem» ∧ g ∧ ¬d

def attribution6 : List String := ["וְהַוְולָד", "מַמְזֵר", "מִזֶּה", "וּמִזֶּה.", "נִיחָא", "דִוְולָד", "מַמְזֵר", "מִן", "הַשֵּׁינִי.", "הַוְולָד", "מַמְזֵר", "מִן", "הָרִאשׁוֹן.", "רִבִּי", "בָּא", "בְשֵׁם", "רִבִּי", "[זְעִירָה]", "אָמַר.", "דְּרִבִּי", "עֲקִיבָה", "הִיא.", "דְּרִבִּי", "עֲקִיבָה", "אָמַר.", "הַבָּא", "עַל", "סוֹטָתוֹ", "הַוְולָד", "מַמְזֵר.", "הַמַּחֲזִיר", "גְּרוּשָּׁתוֹ", "מִשְּׁנִּישֵּׂאת", "הַוְולָד", "מַמְזֵר.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "הִילָא.", "דִּבְרֵי", "הַכֹּל", "הַוְולָד", "כָּשֵּׁר.", "כְּגִיטָּהּ", "כֵּן", "מַמְזֵירָהּ.", "מַה", "נְפַק", "מן", "בֵּינֵיהוֹן.", "נָתַן", "לָהּ", "הַשֵּׁינִי", "גֵט", "וְאַחַר", "כָּךְ", "בָּא", "עָלֶיהָ", "הָרִאשׁוֹן.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "בָּא", "בְשֵׁם", "רִבִּי", "זְעִירָה", "הַוְולָד", "מַמְזֵר", "כְּרִבִּי", "עֲקִיבָה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "הִילָא", "דִּבְרֵי", "הַכֹּל", "הַוְולָד", "כָּשֵּׁר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution6.drop 13).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rav-zera» then decide ((attribution6.drop 16).take 2 = ["רִבִּי", "[זְעִירָה]"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution6.drop 35).take 3 = ["רִבִּי", "יוֹסֵי", "בְשֵׁם"]) else
  false

theorem criterion (d g : Prop) :
    (participant «rabbi-abba» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (test «rabbi-akiva» d g ∧ ¬test «rabbi-ila-jerusalem» d g ↔ d ∧ g) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-akiva»,«rabbi-ila-jerusalem»] at * <;> grind

theorem boundary (d g : Prop) (h : test «rabbi-ila-jerusalem» d g) :
    (participant «rabbi-abba» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (test «rabbi-akiva» True g ∧ ¬test «rabbi-ila-jerusalem» True g ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-akiva»,«rabbi-ila-jerusalem»] at * <;> grind

end Talmud.SecondDivorceEffect
