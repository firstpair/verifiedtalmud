import VerifiedTalmud.Catalog

namespace Talmud.MorningParallel
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:1:11.
MODELING: Compare Yohanan’s restriction of the parallel to evening against Jeremiah’s extension to morning. The loaf objection is not resolved here. -/

def narrow (p : Person) (evening : Prop) := p=«rabbi-yochanan-b-napacha» ∧ evening

def expanded (morning : Prop) (evening : Prop) := morning ∨ evening

theorem contestedApplication (morning : Prop) (evening : Prop) : expanded morning evening ∧ ¬narrow «rabbi-yochanan-b-napacha» evening ↔ morning ∧ ¬evening := by
  unfold narrow expanded at *
  grind

theorem sharedApplication (morning : Prop) (evening : Prop) : evening → (expanded (¬morning) evening ↔ narrow «rabbi-yochanan-b-napacha» evening) := by
  unfold narrow expanded at *
  grind

end Talmud.MorningParallel
