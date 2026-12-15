import VerifiedTalmud.Catalog
/-! 4:6:4. Since one may eat bread with them in the field, they count as food, which may not be used for a plaster. The first flag says they are eaten in the field, the second that they may be brought into the house. Rebbi Yose ben Ḥanina is assumed to be rabbi-yose-b-chanina. Since one may bring them into the house, they may be treated as permitted. The question stands open in the passage; the model records only the two branches. -/
namespace Talmud.PlasterOfUnripeFigs
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵה", "בֶּן", "חֲנִינָה", "בָּעֵי", "פַּגִּין", "מַהוּ", "לַעֲשׂוֹת", "מֵהֶן", "מָלוּגְמָא", "מֵאַחַר", "שֶׁהוּא", "אוֹכֵל", "בָּהֶן", "פִּיתּוֹ", "בַּשָּׂדֶה", "יְהֵא", "אָסוּר.", "אוֹ", "מֵאַחַר", "שֶׁהוּא", "מַכְנִיסָן", "לְתוֹךְ", "הַבַּיִת", "יְהֵא", "מוּתָּר."]

abbrev forbiddenPlaster (eatenInField broughtHome : Bool) : Bool := eatenInField && !broughtHome

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 0).take 5 = ["רִבִּי", "יוֹסֵה", "בֶּן", "חֲנִינָה", "בָּעֵי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 10).take 8 = ["מֵאַחַר", "שֶׁהוּא", "אוֹכֵל", "בָּהֶן", "פִּיתּוֹ", "בַּשָּׂדֶה", "יְהֵא", "אָסוּר."]) ∧
    (forbiddenPlaster true false = true ∧ forbiddenPlaster false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 18).take 8 = ["אוֹ", "מֵאַחַר", "שֶׁהוּא", "מַכְנִיסָן", "לְתוֹךְ", "הַבַּיִת", "יְהֵא", "מוּתָּר."]) ∧
    (forbiddenPlaster e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PlasterOfUnripeFigs
