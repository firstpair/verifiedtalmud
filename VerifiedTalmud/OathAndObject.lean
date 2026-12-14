import VerifiedTalmud.Catalog

namespace Talmud.OathAndObject
open Catalog

/- SOURCE: Shevuot 26a:22–23.
MODELING: Model Yosef’s objection to the claim that the two lapses coincide in the described bread case. Distinguish memory of the oath from recognition of the item. -/

def coincide (p : Person) (remembers : Prop) (recognizes : Prop) := p=«rabbi-elazar-b-pedat» ∧ (¬remembers ↔ ¬recognizes)

def caseData (p : Person) (remembers : Prop) (recognizes : Prop) := p=«rav-yosef-b-chiyya» ∧ remembers ∧ ¬recognizes

theorem oneDirectionFails (remembers : Prop) (recognizes : Prop) : caseData «rav-yosef-b-chiyya» remembers recognizes → ¬(¬recognizes → ¬remembers) ∧ (¬remembers → ¬recognizes) := by
  unfold caseData at *
  grind

theorem missingInformation (remembers : Prop) (recognizes : Prop) : ¬recognizes → (caseData «rav-yosef-b-chiyya» remembers recognizes ↔ ¬coincide «rabbi-elazar-b-pedat» remembers recognizes) := by
  unfold coincide caseData at *
  grind

end Talmud.OathAndObject
