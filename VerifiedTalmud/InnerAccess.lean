import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 6:9:2. Yannai's restricted obstruction compared to Akiva's general objection in :1.
MODEL: Two nested courts with no common eruv. Inner passage is otherwise authorized exactly if the inner court made its own eruv.
-/
namespace Talmud.InnerAccess
open Catalog

def outerOK (v : Person) (outer inner : Prop) :=
  outer ∧ (v = «rabbi-yannai» ∧ inner ∨ v ≠ «rabbi-yannai» ∧ v ≠ «rabbi-akiva»)

theorem difference (o i : Prop) :
    (outerOK «rabbi-yannai» o i ∧ ¬ outerOK «rabbi-akiva» o i) ↔ o ∧ i := by
  simp [outerOK, «rabbi-yannai», «rabbi-akiva»]

theorem agreement (o i : Prop) :
    (outerOK «rabbi-yannai» o i ↔ outerOK «rabbi-akiva» o i) ↔ (o → ¬i) := by
  simp [outerOK, «rabbi-yannai», «rabbi-akiva»]

end Talmud.InnerAccess
