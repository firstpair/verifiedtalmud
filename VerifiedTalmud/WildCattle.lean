import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WildCattle
open Catalog
set_option autoImplicit false

def test (p : Person) (o l t : Nat) (c : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((c ∧ o≤t) ∨ (¬c ∧ l≤t))

def attribution1 : List String := ["משנה:", "הַפְּרוֹטִיּוֹת", "אֲסוּרוֹת", "וְהָרַמָּךְ", "מוּתָּר.", "וְאַדְנֵי", "הַשָּׂדֶה", "חַיָּה.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "מְטַמְּאוֹת", "בְּאוֹהֶל", "כֶּאָדָם.", "הַקּוֹפָּד", "וְחוּלְדַּת", "הַסְּנָאִין", "חַיָּה.", "חוּלְדַּת", "הַסְּנָאִין", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "בֵּית", "שַׁמַּאי", "אוֹמֵר", "מְטַמֵּא", "בִּכְזַיִת", "בְּמַשָּׂא", "וְכַעֲדָשָׁה", "בְמַגָּע.", "שׁוֹר", "בַּר", "מִין", "בְּהֵמָה", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "מִין", "חַיָּה.", "כֶּלֶב", "מִין", "חַיָּה", "רִבִּי", "מֵאִיר", "אוֹמֵר", "מִין", "בְּהֵמָה.", "הַחֲזִיר", "מִין", "בְּהֵמָה.", "הֶעָרוֹד", "מִין", "חַיָּה.", "הַפִּיל", "וְהַקּוֹף", "מִין", "חַיָּה.", "וְהָאָדָם", "מוּתָּר", "עִם", "כּוּלָּן", "לַחֲרוֹשׁ", "וְלִמְשׁוֹךְ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution1.drop 43).take 2 = ["רִבִּי", "מֵאִיר"]) else
  false

theorem difference (o l t : Nat) : (participant «rabbi-meir» = true) ∧
    ((test «rabbi-yose-b-chalafta» o l t False ∧ ¬test «rabbi-yose-b-chalafta» o l t True) ↔ l≤t ∧ t<o) := by
  refine ⟨by decide, ?_⟩
  unfold test at *
  grind

theorem ordering (o l : Nat) : (participant «rabbi-meir» = true) ∧
    ((∃ t, test «rabbi-yose-b-chalafta» o l t False ∧ ¬test «rabbi-yose-b-chalafta» o l t True) ↔ l<o) := by
  refine ⟨by decide, ?_⟩
  unfold test at *
  grind

end Talmud.WildCattle
