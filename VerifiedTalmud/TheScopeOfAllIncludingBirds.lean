import VerifiedTalmud.Catalog
/-! 16b:13. Compare the proposed scope of the subject animals with a livestock-only reading. The model addresses the two animal categories only, leaving qualifications of the actor separate. -/
namespace Talmud.TheScopeOfAllIncludingBirds
open Catalog

def words : List String := ["הכל", "שוחטין", "ולעולם", "שוחטין:", "הכל", "שוחטין", "הכל", "בשחיטה", "ואפילו", "עוף"]

inductive Kind56 where | livestock | bird deriving DecidableEq
open Kind56
abbrev narrow56 (k : Kind56) := k = livestock
abbrev inclusive56 (k : Kind56) := narrow56 k ∨ k = bird

theorem textualCase (k : Kind56) :
    ((words.drop 4).take 6 = ["הכל", "שוחטין", "הכל", "בשחיטה", "ואפילו", "עוף"]) ∧
    ((inclusive56 k ∧ ¬ narrow56 k) ↔ k = bird) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Kind56) :
    ((words.drop 6).take 4 = ["הכל", "בשחיטה", "ואפילו", "עוף"]) ∧
    (narrow56 k → inclusive56 k) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact Or.inl h

end Talmud.TheScopeOfAllIncludingBirds
