import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 1:3:3. Ishmael and Akiva read the general and particular clauses differently. The text names fish, locusts, truffles and mushrooms.
MODEL: Features are interpretive classifications, not biology. The reading of the second list as alternatives follows the English.
-/
namespace Talmud.TitheClassification
open Catalog

structure Features where
  earth : Prop
  fruit : Prop
  derivative : Prop
  preparation : Prop

def eligible (v : Person) (x : Features) :=
  if v = «rabbi-yishmael-b-elisha» then x.earth else x.fruit ∨ x.derivative ∨ x.preparation

theorem split (x : Features) :
    (eligible «rabbi-akiva» x ∧ ¬ eligible «rabbi-yishmael-b-elisha» x) ↔
      ¬ x.earth ∧ (x.fruit ∨ x.derivative ∨ x.preparation) := by
  simp [eligible, «rabbi-akiva», «rabbi-yishmael-b-elisha»]
  grind

theorem implication :
    (∀ x, eligible «rabbi-yishmael-b-elisha» x → eligible «rabbi-akiva» x) ↔
    (∀ x : Features, x.earth → x.fruit ∨ x.derivative ∨ x.preparation) := by
  simp [eligible, «rabbi-akiva», «rabbi-yishmael-b-elisha»]

theorem converseModel :
    ∃ x, eligible «rabbi-yishmael-b-elisha» x ∧ ¬ eligible «rabbi-akiva» x := by
  exact ⟨⟨True,False,False,False⟩,by simp [eligible, «rabbi-akiva», «rabbi-yishmael-b-elisha»]⟩

end Talmud.TitheClassification
