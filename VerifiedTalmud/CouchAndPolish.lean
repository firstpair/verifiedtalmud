import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CouchAndPolish
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:5:23.
MODELING: Jeremiah's classification by weaving is challenged by the frame being polished. Formalize the reply by allowing the perforated Caesarean construction as the exception. Do not claim that all such couches have holes. -/

def bed (p : Person) (onFrame : Prop) := p=«rabbi-yirmeyah» ∧ onFrame

def objection (onFrame : Prop) (polished : Prop) := onFrame → ¬polished

def answer (onFrame : Prop) (polished : Prop) (holes : Prop) := onFrame → ¬polished ∨ holes

def attribution23 : List String := ["אֵי", "זוֹ", "הִיא", "מִיטָּה", "וְאֵי", "זוֹ", "הִיא", "דַּרְגֵּשׁ.", "אָמַר", "רִבִּי", "יִרְמְיָה.", "כָּל", "שֶׁמְסָרְגִין", "עַל", "גּוּפָהּ", "זוֹ", "הִיא", "מִיטָּה.", "וְכָל", "שֶׁאֵין", "מְסָרְגִין", "עַל", "גּוּפָהּ", "זוֹ", "הִיא", "דַּרְגֵּשׁ.", "וְהָא", "תַנִּינָן.", "הַמִּיטָּה", "וְהָעֲרִיסָה", "מִשֶּׁיְּשׁוּפֵם", "בְּעוֹר", "הַדָּג.", "אִם", "מְסָרֵג", "הוּא", "עַל", "גּוּפָהּ", "לְאֵי", "זֶה", "דָבָר", "הוּא", "שָׁפָהּ.", "אָמַר", "רִבִּי", "לָעְזָר.", "תִּיפְתָּר", "בְּאִילֵּין", "עַרְסָתָא", "קַיְסָרִיָיתָא", "דְּאִית", "לָהּ", "נִיקְבָן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution23.drop 44).take 2 = ["רִבִּי", "לָעְזָר."]) else
  false

theorem onlyException (onFrame : Prop) (polished : Prop) (holes : Prop) : (participant «rabbi-elazar-b-pedat» = true) ∧
    (answer onFrame polished holes ∧ ¬objection onFrame polished ↔ bed «rabbi-yirmeyah» onFrame ∧ polished ∧ holes) := by
  refine ⟨by decide, ?_⟩
  unfold bed objection answer at *
  grind

theorem evidenceAgainstTheClassification (onFrame : Prop) (polished : Prop) (holes : Prop) : (participant «rabbi-elazar-b-pedat» = true) ∧
    (polished → ¬holes → (answer onFrame polished holes ↔ ¬bed «rabbi-yirmeyah» onFrame)) := by
  refine ⟨by decide, ?_⟩
  unfold bed answer at *
  grind

end Talmud.CouchAndPolish
