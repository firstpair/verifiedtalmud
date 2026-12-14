import VerifiedTalmud.Catalog

namespace Talmud.ExplanationsForFlax
open Catalog

/- SOURCE: Zevachim 94b:4–5.
MODELING: Test candidate explanations against the intended distinction of flax from grain and hides. Rava’s name occurs in brackets. The comparator exclusions concern this ground only. -/

def target (p : Person) (flax : Prop) (grain : Prop) (hides : Prop) := p=rava ∧ flax ∧ ¬grain ∧ ¬hides

def sprouting (flax : Prop) (grain : Prop) := flax → grain

def discharge (flax : Prop) (hides : Prop) := flax → hides

theorem twoOverextensions (flax : Prop) (grain : Prop) (hides : Prop) : target rava flax grain hides → ¬sprouting flax grain ∧ ¬discharge flax hides := by
  unfold target sprouting discharge at *
  grind

theorem independentObjections  : sprouting True True ∧ ¬discharge True False ∧ discharge True True ∧ ¬sprouting True False := by
  unfold sprouting discharge at *
  grind

end Talmud.ExplanationsForFlax
