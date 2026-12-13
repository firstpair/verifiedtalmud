import VerifiedTalmud.Catalog

namespace Talmud.HeavenlyGreetings
open Catalog

/- SOURCE: Taanit 21b:14.
MODELING: Schedules of the greetings in the narrative only. Every day is a possible day, Friday eve is represented by the Sabbath-eve predicate. No historical calendar or numerical comparison of merit. -/

def greeted (p : Person) (sabbathEve atonementEve : Prop) :=
  p = «abba-the-bloodletter» ∨ (p = «abaye» ∧ sabbathEve) ∨
    (p = «rava» ∧ atonementEve)

theorem patterns (s y : Prop) :
    greeted «abba-the-bloodletter» s y ∧
    (greeted «abaye» s y ↔ s) ∧ (greeted «rava» s y ↔ y) := by
  have a : «abaye» ≠ «abba-the-bloodletter» := by decide
  have b : «rava» ≠ «abba-the-bloodletter» := by decide
  have c : «abaye» ≠ «rava» := by decide
  simp [greeted,a,b,c,Ne.symm c]

theorem overlap (s y : Prop) :
    greeted «abba-the-bloodletter» s y ∧ greeted «abaye» s y ∧
    greeted «rava» s y ↔ s ∧ y := by
  have h := patterns s y
  rw [h.2.1,h.2.2]
  exact and_iff_right h.1

theorem inclusion (s y : Nat → Prop) :
    (∀ d, greeted «rava» (s d) (y d) → greeted «abaye» (s d) (y d)) ↔
    (∀ d, y d → s d) := by
  simp only [fun d => (patterns (s d) (y d)).2.1, fun d => (patterns (s d) (y d)).2.2]

theorem notNested :
    greeted «rava» False True ∧ ¬ greeted «abaye» False True := by
  have h := patterns False True
  exact ⟨h.2.2.mpr trivial,fun e => h.2.1.mp e⟩

end Talmud.HeavenlyGreetings
