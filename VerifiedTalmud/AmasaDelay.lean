import VerifiedTalmud.Catalog

namespace Talmud.AmasaDelay
open Catalog

/- SOURCE: Sanhedrin 49a:4–6.
MODELING: Only the inference from delay and the exception for study. Express Joab’s argument and Solomon’s response as competing classifications within this single case. Treat three days as an inclusive deadline in counted days. -/

def accusation (speaker subject : Person) (day : Nat) :=
  speaker = «yoav» ∧ subject = «amasa» ∧ 3 < day
def sustained (judge subject : Person) (day : Nat) (study : Prop) :=
  judge = «king-solomon» ∧ subject = «amasa» ∧ 3 < day ∧ ¬ study

theorem disagreement (d : Nat) (s : Prop) :
    (accusation «yoav» «amasa» d ∧ ¬ sustained «king-solomon» «amasa» d s) ↔
    3 < d ∧ s := by
  simp [accusation,sustained]
  <;> grind

theorem lateBy (d : Nat) (h : accusation «yoav» «amasa» d) (k : Nat) :
    ¬ sustained «king-solomon» «amasa» (d+k) True ∧ accusation «yoav» «amasa» (d+k) := by
  simp [accusation,sustained] at *
  <;> omega

theorem insufficient (d : Nat) (late : accusation «yoav» «amasa» d) :
    ¬ ∃ classify : Nat → Prop, ∀ s : Prop, classify d ↔ sustained «king-solomon» «amasa» d s := by
  rintro ⟨f,h⟩
  have a := (h False).mpr ⟨rfl,rfl,late.2.2,id⟩
  exact ((h True).mp a).2.2.2 trivial

end Talmud.AmasaDelay
