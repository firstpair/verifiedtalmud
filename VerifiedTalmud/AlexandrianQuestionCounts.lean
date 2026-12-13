import VerifiedTalmud.Catalog

namespace Talmud.AlexandrianQuestionCounts
open Catalog

/- SOURCE: Niddah 69b:17–18.
MODELING: Read the four classes as disjoint counts of questions. The first wisdom question groups five subjects. Keep the printed Ḥinnana patronymic without conflating it with a catalog identity. -/

def classes (wisdom : Nat) (narrative : Nat) (ignorance : Nat) (conduct : Nat) (total : Nat) := wisdom=3 ∧ narrative=3 ∧ ignorance=3 ∧ conduct=3 ∧ total=wisdom+narrative+ignorance+conduct

theorem groupedSubjects (wisdom : Nat) (narrative : Nat) (ignorance : Nat) (conduct : Nat) (total : Nat) : classes wisdom narrative ignorance conduct total → total=12 ∧ (wisdom-1+5)+narrative+ignorance+conduct=16 := by
  unfold classes at *
  grind

theorem inferringTheLastClass (wisdom : Nat) (narrative : Nat) (ignorance : Nat) (conduct : Nat) (total : Nat) : classes wisdom narrative ignorance conduct total → ∀ w c, w+ignorance+narrative+c=total → wisdom<w → c<conduct := by
  unfold classes at *
  grind

end Talmud.AlexandrianQuestionCounts
