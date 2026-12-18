import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PeaYear
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 2:5:1.
MODELING: Assume rooting no later than pod formation. Compare Simeon’s extension of the root test for large peas with the stated pod test. -/

def first (p : Person) (roots : Nat) (year : Nat) := p=«shimon-bar-yochai» ∧ roots<year

def second (pods : Nat) (year : Nat) := pods<year

def attribution1 : List String := ["משנה:", "הָאוֹרֶז", "וְהַדּוֹחָן", "וְהַפְּרָגִין", "וְהַשּׁוּמְשְׁמִין", "שֶׁהִשְׁרִישׁוּ", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "מִתְעַשְּׂרִין", "לְשֶׁעָבָר", "וּמוּתָּרִין", "בַּשְּׁבִיעִית.", "וְאִם", "לָאו", "אֲסוּרִין", "בַּשְּׁבִיעִית", "וּמִתְעַשְּׂרִין", "לַֹשָּׁנָה", "הַבָּאָה.", "רִבִּי", "שִׁמְעוֹן", "שְׁזוּרִי", "אוֹמֵר", "פּוּל", "הַמִּצְרִי", "שֶׁזְּרָעוֹ", "לְזֶרַע", "בַּתְּחִילָּה", "כְּיוֹצֵא", "בָהֶן.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "אֲפוּנִין", "הַגַּמַּלּוֹנִים", "כְּיוֹצֵא", "בָהֶן.", "רִבִּי", "לָעְזָר", "אוֹמֵר", "אֲפוּנִים", "הַגַּמְלוֹנִים", "שֶׁתִּירְמְלוּ", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-shezuri» then decide ((attribution1.drop 20).take 3 = ["רִבִּי", "שִׁמְעוֹן", "שְׁזוּרִי"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((attribution1.drop 38).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem splitYear (roots : Nat) (pods : Nat) (year : Nat) : (participant «rabbi-shimon-shezuri» = true ∧
     participant «rabbi-elazar-b-shamua» = true) ∧
    (roots≤pods → (¬(first «shimon-bar-yochai» roots year ↔ second pods year) ↔ roots<year ∧ year≤pods)) := by
  refine ⟨by decide, ?_⟩
  unfold first second at *
  grind

theorem earliestSplit (roots : Nat) (pods : Nat) : (participant «rabbi-shimon-shezuri» = true ∧
     participant «rabbi-elazar-b-shamua» = true) ∧
    (first «shimon-bar-yochai» roots (roots+1) ∧ ¬second pods (roots+1) ↔ roots<pods) := by
  refine ⟨by decide, ?_⟩
  unfold first second at *
  grind

end Talmud.PeaYear
