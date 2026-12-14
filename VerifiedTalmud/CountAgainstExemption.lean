import VerifiedTalmud.Catalog

namespace Talmud.CountAgainstExemption
open Catalog

/- SOURCE: Shabbat 72b:6–7.
MODELING: Use Rava’s dilemma as a restriction to two possible counts. Test the proposed complete exemption without settling the number. -/

def question (p : Person) (count : Nat) := p=rava ∧ (count=1 ∨ count=2)

def escape (count : Nat) := count=0

theorem incompatibility (count : Nat) : question rava count → ¬escape count := by
  unfold question escape at *
  grind

theorem weakeningTheExemption  : ∀ n : Nat, (∃ k, question rava k ∧ k≤n) ↔ n≥1 := by
  unfold question
  intro n
  constructor
  · grind
  · intro h
    exact ⟨1,by grind⟩

end Talmud.CountAgainstExemption
