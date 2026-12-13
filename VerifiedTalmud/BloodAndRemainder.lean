import VerifiedTalmud.Catalog
/-! 77b:14. ANALOGY For blood and meat or handful and remainder, test whether the first component can be used when the second is absent. -/
namespace Talmud.BloodAndRemainder
open Catalog

inductive Rite where | sacrifice | flour deriving DecidableEq
def proceed (p : Person) (_ : Rite) (first second : Prop) :=
  first ∧ (p = «rabbi-eliezer-b-hyrcanus» ∨ second)

theorem disagreement (r : Rite) (a b : Prop) :
    (proceed «rabbi-eliezer-b-hyrcanus» r a b ∧ ¬proceed «rabbi-yehoshua-b-hananyah» r a b) ↔ a ∧ ¬b := by
  simp [proceed,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide]; grind

theorem paired (a b : Prop) :
    (proceed «rabbi-yehoshua-b-hananyah» .sacrifice a b ↔ proceed «rabbi-yehoshua-b-hananyah» .flour b a) ∧
    ((proceed «rabbi-eliezer-b-hyrcanus» .sacrifice a b ↔ proceed «rabbi-eliezer-b-hyrcanus» .flour b a) ↔ (a ↔ b)) := by
  simp [proceed,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide,and_comm]

end Talmud.BloodAndRemainder
