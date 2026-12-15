import VerifiedTalmud.Catalog
/-! 3:11:2. The first flag marks a structure that collapsed, the second Rebbi Joḥanan’s view. Rebbi Joḥanan says he gave up his right, so after a collapse he keeps no right to rebuild. The flags are as before. Resh Laqish says he did not give up his right, so he keeps it whether or not the structure collapsed; a baraita on protrusions that collapsed supports him. -/
namespace Talmud.RebuildingTheCollapsedHollow
open Catalog

def words : List String := ["הלכה:", "אֵין", "עוֹשִׂין", "חָלָל", "כול׳.", "נָפְלוּ", "וּמְבַקֵּשׁ", "לִבְנוֹתָן.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "וִויתֵּר.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "לֹא", "וִויתֵּר.", "מַתְנִיתָא", "מְסַיְיעָה", "לְדֵין", "וּמַתְנִיתָא", "מְסַיְיעָה", "לְדֵין.", "מַתְנִיתָא", "מְסַיְיעָה", "לְרִבִּי", "יוֹחָנָן.", "מִי", "שֶׁהָיְתָה", "דֶרֶךְ", "הָרַבִּים", "עוֹבֶרֶת", "בְּתוֹךְ", "שָׂדֵהוּ", "וּנְטָלָהּ", "וְנָתַן", "לָהֶן", "מִן", "הַצַּד.", "מַה", "שֶׁנָּתַן", "נָתַן", "וּשֶׁלּוֹ", "לֹא", "הִגִּיעוֹ.", "מַתְנִיתָא", "מְסַיְיעָה", "לְרֵישׁ", "לָקִישׁ.", "לָקַח", "חָצֵר", "וּבָהּ", "זִיזִין", "וּכְּצוֹצְטֵרָאוֹת", "וְנָפְלוּ", "בּוֹנֶה", "אוֹתָן", "כְּחֶזְקָתָן."]

abbrev keepsRight (collapsed followsYochanan : Bool) : Bool := !collapsed || !followsYochanan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 3 = ["רֵישׁ", "לָקִישׁ", "אָמַר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 4 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "וִויתֵּר."]) ∧
    (keepsRight true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 5 = ["רֵישׁ", "לָקִישׁ", "אָמַר.", "לֹא", "וִויתֵּר."]) ∧
    (keepsRight c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RebuildingTheCollapsedHollow
