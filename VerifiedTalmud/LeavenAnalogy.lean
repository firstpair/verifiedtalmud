import VerifiedTalmud.Catalog

namespace Talmud.LeavenAnalogy
open Catalog

/- SOURCE: Beitzah 7b:7–11.
MODELING: Track the two possible directions of inference to the same measure in the debate, prior to any restriction of its domain. Variables mean that the measure applies to each kind. Model Rabbi Zeira's equation within the scope in which it is invoked, leaving the schools distinct from their founders. -/

def strength (leaven : Prop) (bread : Prop) := bread → leaven

def edibility (leaven : Prop) (bread : Prop) := leaven → bread

def equalCase (p : Person) (leaven : Prop) (bread : Prop) := p=«rav-zera» ∧ (leaven ↔ bread)

theorem twoDirections (leaven : Prop) (bread : Prop) : (equalCase «rav-zera» leaven bread ↔ strength leaven bread ∧ edibility leaven bread) ∧ (strength leaven bread ∧ ¬equalCase «rav-zera» leaven bread ↔ leaven ∧ ¬bread) := by
  unfold strength edibility equalCase at *
  grind

theorem breadAlone (leaven : Prop) (bread : Prop) : bread → (edibility leaven bread ∧ ¬equalCase «rav-zera» leaven bread ↔ ¬leaven) := by
  unfold edibility equalCase at *
  grind

end Talmud.LeavenAnalogy
