import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 8:1:8. Tarfon starts from the pool’s adequacy and Akiva from the person’s impurity.
MODEL: For an earlier immersion record affirmative proof of adequacy or deficiency at that time. Exclude conflicting proofs.
-/
namespace Talmud.ReservoirPresumptions
open Catalog

def test (v : Person) (full deficient : Prop) := ¬(full ∧ deficient) ∧ (v=«rabbi-tarfon» ∧ ¬deficient ∨ v=«rabbi-akiva» ∧ full)

theorem criterion (f d : Prop) :
    test «rabbi-tarfon» f d ∧ ¬test «rabbi-akiva» f d ↔ ¬f ∧ ¬d := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

theorem boundary (f d : Prop) (_h : test «rabbi-tarfon» f d) (_k : ¬test «rabbi-akiva» f d) :
    (test «rabbi-tarfon» True d ∧ test «rabbi-akiva» True d) ∧ (¬test «rabbi-tarfon» f True ∧ ¬test «rabbi-akiva» f True) := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

end Talmud.ReservoirPresumptions
