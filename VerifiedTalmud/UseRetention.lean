import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 8:4:3. Rav's movable-item qualification and the watering obligation in the coop case. Compare Judah’s exception at 8:4:1.
MODEL: A retained right of access is assumed for the coop. Test only this ground for avoiding obstruction.
-/
namespace Talmud.UseRetention
open Catalog

def retained (v : Person) (movable access water : Prop) :=
  movable ∨ (v = «rav» ∧ access ∧ water)

def obstructs (v : Person) (ordinary retainedUse : Prop) :=
  ordinary ∧ (v = «rabbi-yehudah-b-ilai» → ¬ retainedUse)

theorem intervention (o m a w : Prop) :
    (obstructs «rabbi-yehudah-b-ilai» o m ∧
     ¬ obstructs «rabbi-yehudah-b-ilai» o (retained «rav» m a w)) ↔
      o ∧ ¬ m ∧ a ∧ w := by
  simp [obstructs,retained]; grind

theorem accessOnly :
    ¬ ∀ w, retained «rav» False True w := by
  intro h
  simpa [retained] using h False

end Talmud.UseRetention
