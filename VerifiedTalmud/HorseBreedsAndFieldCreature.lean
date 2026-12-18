import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:4:2–3. A true flag marks the ramakh. A false flag marks the other animal named beside it. The flag records whether its cord is intact. The description is reported as given, without identifying the creature. -/
namespace Talmud.HorseBreedsAndFieldCreature
open Catalog

def paragraph2 : List String := ["הלכה:", "הַפְּרוֹטִיּוֹת", "אֲסוּרוֹת", "וְהָרַמָּךְ", "מוּתָּר", "כול'.", "רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "לָעְזָר", "רַמְכָה", "דְּלָא", "כַלִינֹס.", "כְּמַה", "דְּתֵימַר", "בְּנֵי", "הָרַמָּכִים."]
def paragraph3 : List String := ["אַבְנֵי", "הַשָּׂדֶה", "חַיָּה.", "יַיסִי", "עַרְקִיי", "בַּר", "נַשׁ", "דְּטוּר", "הוּא", "וְהוּא", "חַיי", "מִן", "טִיבוּרֵייהּ", "אִיפְסַק", "טִיבוּרֵייהּ", "לָא", "חַיי.", "רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא", "בְּשֵׁם", "רִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה", "טַעֲמָא", "דְּרִבִּי", "יוֹסֵי", "וְכָל", "אֲשֶׁר", "יִגַּע", "עַל", "פְּנֵי", "הַשָּׂדֶה", "בְּגָדֵל", "עַל", "פְּנֵי", "הַשָּׂדֶה."]

def words : List String := paragraph2 ++ paragraph3
abbrev allowed (ramakh : Bool) := ramakh
abbrev lives (cordIntact : Bool) := cordIntact

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 7).take 1 = ["אִימִּי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 1 = ["לָעְזָר"]) else
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 36).take 3 = ["חָמָא", "בַּר", "עוּקְבָּא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 41).take 3 = ["יוֹסֵי", "בֶן", "חֲנִינָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «yassi-from-arke» then decide ((paragraph3.drop 3).take 2 = ["יַיסִי", "עַרְקִיי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((paragraph3.drop 26).take 3 = ["טַעֲמָא", "דְּרִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (r : Bool) :
    (participant «yassi-from-arke» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    ((inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 1).take 4 = ["הַפְּרוֹטִיּוֹת", "אֲסוּרוֹת", "וְהָרַמָּךְ", "מוּתָּר"]) ∧
    (allowed r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (participant «yassi-from-arke» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    ((inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 27).take 8 = ["וְהוּא", "חַיי", "מִן", "טִיבוּרֵייהּ", "אִיפְסַק", "טִיבוּרֵייהּ", "לָא", "חַיי."]) ∧
    (lives c = false ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HorseBreedsAndFieldCreature
