import VerifiedTalmud.Catalog
/-! Yevamot 76b:11–17. SOURCE: Saul's lineage question and
Doeg's further challenge. MODEL: restrict to the two branches named,
and distinguish evidence about ancestry from a second objection.
This represents the questions, not historical eligibility. -/
namespace Talmud.RoyalEligibilityTest
open Catalog

def branch (questioner subject ancestor : Person) (royal : Bool) :=
  questioner=«king-saul» ∧ subject=«king-david» ∧
    ((ancestor=«perez» ∧ royal=true) ∨ (ancestor=«zerah» ∧ royal=false))

theorem exclusive (p : Person) (a b : Bool)
    (h : branch «king-saul» «king-david» p a) (k : branch «king-saul» «king-david» p b) : a=b := by
  have ne : «perez» ≠ «zerah» := by decide
  unfold branch at *
  grind

theorem determine (p q : Person) (a : Bool)
    (h : branch «king-saul» «king-david» p a) (k : branch «king-saul» «king-david» q a) : p=q := by
  unfold branch at *
  grind

theorem alternatives :
    branch «king-saul» «king-david» «perez» true ∧ branch «king-saul» «king-david» «zerah» false := by
  simp [branch]

def objection (challenger defender woman : Person) (excludeWomen : Bool) :=
  challenger=«doeg» ∧ defender=«abner» ∧ woman=«ruth» ∧ excludeWomen=true

theorem separate (p : Person) (a : Bool) (h : branch «king-saul» «king-david» p a) :
    (∃ b, branch «king-saul» «king-david» p a ∧ objection «doeg» «abner» «ruth» b) ∧
    (∃ b, branch «king-saul» «king-david» p a ∧ ¬ objection «doeg» «abner» «ruth» b) := by
  exact ⟨⟨true,h,by simp [objection]⟩,⟨false,h,by simp [objection]⟩⟩

theorem joint (p : Person) (b : Bool) :
    (branch «king-saul» «king-david» p true ∧ ¬ objection «doeg» «abner» «ruth» b) ↔ p=«perez» ∧ b=false := by
  simp [branch,objection]

end Talmud.RoyalEligibilityTest
