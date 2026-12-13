import VerifiedTalmud.Catalog

namespace Talmud.CompleteWordAnalogy
open Catalog

/- SOURCE: Shabbat 108a:6–7.
MODELING: Track Rav's selection of the exact word and the fruit-bearing analogy in his exchange with Karna. This is a lexical test of a proposed proof text. -/

def matchRoot (root : Prop) := root

def exactForm (p : Person) (root : Prop) (complete : Prop) := p=rav ∧ root ∧ complete

def parallel (root : Prop) (complete : Prop) (fruitful : Prop) := root ∧ complete ∧ fruitful

theorem rivalReadings (root : Prop) (complete : Prop) (fruitful : Prop) : matchRoot root → ¬exactForm rav root complete → ¬parallel root complete fruitful ∧ ¬complete := by
  unfold matchRoot exactForm parallel at *
  grind

theorem twoGaps (root : Prop) (complete : Prop) (fruitful : Prop) : matchRoot root → (¬parallel root complete fruitful ↔ ¬exactForm rav root complete ∨ ¬fruitful) := by
  unfold matchRoot exactForm parallel at *
  grind

end Talmud.CompleteWordAnalogy
