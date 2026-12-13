import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:1:12. The Jerusalem account names Hillel among two at Jericho and Shmuel HaKatan among two at Yavne.
MODEL: Assume the elders correctly identified Shmuel as the other Jericho candidate. Keep the second Yavne candidate variable.
-/
namespace Talmud.JerichoSecondCandidate
open Catalog

def test (v other : Person) (later : Prop) := (¬later ∧ (v=«hillel» ∨ v=«shmuel-the-little»)) ∨ (later ∧ (v=«shmuel-the-little» ∨ v=other))

theorem criterion (x : Person) (h : x≠«hillel») (v : Person) :
    test v x False ∧ test v x True ↔ v=«shmuel-the-little» := by
  simp [test,«hillel»,«shmuel-the-little»] at * <;> grind

theorem boundary (x : Person) :
    (test «hillel» x True ∧ test «shmuel-the-little» x True) ↔ x=«hillel» := by
  simp [test,«hillel»,«shmuel-the-little»] at * <;> grind

end Talmud.JerichoSecondCandidate
