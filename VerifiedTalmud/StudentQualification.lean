import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 2b:3. Abaye objects that the phrase literally suggests learning and analysis together. Rava infers inclusion of either alone from redundancy.
MODEL: isolate the qualifications, not the whole liability test. The ordinary reading is an objection, not an independent ruling by Abaye.
-/
namespace Talmud.StudentQualification
open Catalog

def covered (v : Person) (learning analysis : Prop) :=
  (v = «abaye» ∧ learning ∧ analysis) ∨
  (v = «rava» ∧ (learning ∨ analysis))

theorem distinguishing (l a : Prop) :
    (covered «rava» l a ∧ ¬covered «abaye» l a) ↔ ¬ (l ↔ a) := by
  simp [covered,«rava»,«abaye»]
  grind

theorem reportGap {α : Type} (l a : α → Prop) :
    (∀ x, covered «abaye» (l x) (a x) ↔ covered «rava» (l x) (a x)) ↔
      (∀ x, l x ↔ a x) := by
  simp [covered,«rava»,«abaye»]
  grind

theorem pooled (l a m b : Prop)
    (x : ¬covered «abaye» l a) (y : ¬covered «abaye» m b) :
    covered «abaye» (l ∨ m) (a ∨ b) ↔
      covered «rava» l a ∧ covered «rava» m b ∧ ¬(l ↔ m) := by
  simp [covered,«rava»,«abaye»] at *
  grind

end Talmud.StudentQualification
