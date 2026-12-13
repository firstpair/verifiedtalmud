import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 91a:7. Rav Pappa distinguishes his answers to the household of Rav Pappa bar Abba at 91a:8–9.
MODEL: Classify a sample made up of the two questions only. The two identical prohibitions are compared with his own retrospective assessment.
-/
namespace Talmud.PairedAnswers
open Catalog

def judgedRight (v : Person) (milk pen : Nat) (forbidBoth : Bool) :=
  if v = «rav-pappa» ∧ forbidBoth then milk else pen

theorem equalPerformance (m p : Nat) :
    judgedRight «rav-pappa» m p true = judgedRight «rav-pappa» m p false ↔ m=p := by
  simp [judgedRight]

theorem uniformLoss (m p : Nat) (hm : 0 < m) (hp : 0 < p) (choice : Bool) :
    judgedRight «rav-pappa» m p choice < m+p := by
  cases choice <;> simp [judgedRight] <;> omega

theorem originalPair (choice : Bool) :
    judgedRight «rav-pappa» 1 1 choice = 1 := by
  cases choice <;> simp [judgedRight]

end Talmud.PairedAnswers
