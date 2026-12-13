import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 9:8:2. Joshua ben Levi affirms the direction of Joshua’s two inferences in 9:8:1 in the face of reversed reports.
MODEL: Test the direction of a proposed implication, independently of the validity of the analogy.
-/
namespace Talmud.ReversedImplications
open Catalog

def direction (report : Person) (forward : Bool) (base target : Prop) :=
  report = «rabbi-yehoshua-b-levi» ∧ (if forward then base → target else target → base)

theorem distinguishes (a b : Prop) :
    (direction «rabbi-yehoshua-b-levi» true a b ↔ direction «rabbi-yehoshua-b-levi» false a b)
      ↔ (a ↔ b) := by
  simp [direction]; grind

theorem sages :
    ¬ direction «rabbi-yehoshua-b-levi» true True False ∧
      direction «rabbi-yehoshua-b-levi» false True False := by
  simp [direction]

theorem pair (weekday adult : Prop) :
    (direction «rabbi-yehoshua-b-levi» true True weekday ∧
     direction «rabbi-yehoshua-b-levi» true True adult) ↔ weekday ∧ adult := by
  simp [direction]

end Talmud.ReversedImplications
