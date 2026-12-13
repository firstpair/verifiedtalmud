import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 2:6:3. Resh Lakish and Johanan differ on the scope of Joshua's disagreement with the Sages about a hollow staff.
MODEL: compare contact and complete immersion. Hold the other conditions for purification fixed.
-/
namespace Talmud.StaffImmersion
open Catalog

def permits (report : Person) (severe full : Prop) :=
  full ∨ (report = «rabbi-shimon-b-lakish» ∧ ¬severe) ∨ report = «rabbi-yochanan-b-napacha»

theorem exactDifference (s f : Prop) :
    (permits «rabbi-yochanan-b-napacha» s f ∧
      ¬permits «rabbi-shimon-b-lakish» s f) ↔ s ∧ ¬f := by
  simp [permits,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»]
  grind

theorem weakExamples (s : Prop) :
    (∀ f, permits «rabbi-shimon-b-lakish» s f ↔
      permits «rabbi-yochanan-b-napacha» s f) ↔ ¬s := by
  constructor
  · intro h
    have := h False
    simp [permits,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at this
    exact this
  · intro h f
    simp [permits,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»,h]

theorem completeOnly (s : Prop) :
    (∀ f, permits «rabbi-shimon-b-lakish» s f ↔ f) ↔ s := by
  constructor
  · intro h
    have := h False
    simp [permits,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at this
    exact this
  · intro h f
    simp [permits,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»,h]

end Talmud.StaffImmersion
