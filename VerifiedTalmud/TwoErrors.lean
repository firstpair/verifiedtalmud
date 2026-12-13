import VerifiedTalmud.Catalog
/-! 52b:2–3. ANALYSIS Separate Rav Yosef’s two objections to the reported judgment. No instructions for a penalty enter the model. -/
namespace Talmud.TwoErrors
open Catalog

inductive Issue where
  | precedent (author : Person)
  | jurisdiction
  deriving DecidableEq

def objections (critic judge : Person) : List Issue :=
  if critic = «rav-yosef-b-chiyya» ∧ judge = «rav-hama-b-tuviyah» then [.precedent «rav-matenah», .jurisdiction] else []

def survives (c j : Person) (repair : Issue) :=
  (objections c j).erase repair

theorem independent (i : Issue) :
    (survives «rav-yosef-b-chiyya» «rav-hama-b-tuviyah» i).length ≥ 1 := by
  cases i with
  | jurisdiction => decide
  | precedent p =>
    by_cases e : p = «rav-matenah»
    · subst p; decide
    · have d : Issue.precedent «rav-matenah» ≠ Issue.precedent p := by simp [Ne.symm e]
      simp [survives,objections,d]

theorem complete (a b : Issue) :
    (survives «rav-yosef-b-chiyya» «rav-hama-b-tuviyah» a).erase b = [] ↔
      (a = .precedent «rav-matenah» ∧ b = .jurisdiction) ∨
      (a = .jurisdiction ∧ b = .precedent «rav-matenah») := by
  have h : objections «rav-yosef-b-chiyya» «rav-hama-b-tuviyah» = [.precedent «rav-matenah»,.jurisdiction] := by decide
  unfold survives
  rw [h]
  by_cases x : a = .precedent «rav-matenah»
  · subst a; simp [List.erase_cons] <;> grind
  by_cases y : a = .jurisdiction
  · subst a; simp [List.erase_cons] <;> grind
  simp [x,y,Ne.symm x,Ne.symm y] <;> grind

end Talmud.TwoErrors
