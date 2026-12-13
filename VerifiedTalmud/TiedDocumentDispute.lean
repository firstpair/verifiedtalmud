import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 81b:14-20. The reported disagreement over a supplementary witness covers four through seven ties with one signature missing. Zeira challenges the three-tie exception.
MODEL: Use the initial report before that objection. Compare a relative otherwise eligible with an otherwise disqualified stranger.
-/
namespace Talmud.TiedDocumentDispute
open Catalog

def test (v : Person) (ties signed : Nat) (relative : Prop) := ties=signed+1 ∧ 3≤ties ∧ ties≤7 ∧ (v=«rabbi-shimon-b-nannas» ∧ (relative ∨ 3<ties) ∨ v=«rabbi-akiva» ∧ relative)

theorem criterion (t s : Nat) (r : Prop) :
    test «rabbi-shimon-b-nannas» t s r ∧ ¬test «rabbi-akiva» t s r ↔ t=s+1 ∧ 3≤s ∧ s≤6 ∧ ¬r := by
  simp [test,«rabbi-shimon-b-nannas»,«rabbi-akiva»] at * <;> grind

theorem boundary (t s : Nat) (_h : t=s+1) (_k : 3≤t) (_j : t≤7) :
    (∀ r : Prop, test «rabbi-shimon-b-nannas» t s r ↔ test «rabbi-akiva» t s r) ↔ s=2 := by
  constructor
  · intro h
    have := h False
    simp [test,«rabbi-shimon-b-nannas»,«rabbi-akiva»] at * <;> omega
  · intro h r
    simp [test,«rabbi-shimon-b-nannas»,«rabbi-akiva»] at * <;> grind

end Talmud.TiedDocumentDispute
