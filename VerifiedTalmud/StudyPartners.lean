import VerifiedTalmud.Catalog
/-! 84a:16–17. Count only objections and replies in the two descriptions. Supporting citations are a different kind of exchange. The totals for repeated teachings extrapolate the stated pattern. -/
namespace Talmud.StudyPartners
open Catalog

def discussion (teacher partner : Person) (n objections replies : Nat) :=
  teacher = «rabbi-yochanan-b-napacha» ∧ ((partner = «rabbi-shimon-b-lakish» ∧ objections = 24*n ∧ replies = objections) ∨
    (partner = «rabbi-elazar-b-pedat» ∧ objections = 0 ∧ replies = 0))

theorem pairs (n a b : Nat) (h : discussion «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» n a b) :
    a + b = 48*n ∧ a = b := by
  have d : «rabbi-shimon-b-lakish» ≠ «rabbi-elazar-b-pedat» := by decide
  rcases h.2 with ⟨_,rfl,rfl⟩ | ⟨e,_,_⟩
  · omega
  · exact (d e).elim

theorem identify (p : Person) (n a b : Nat) (hn : 0 < n)
    (h : discussion «rabbi-yochanan-b-napacha» p n a b) : (0 < a ↔ p = «rabbi-shimon-b-lakish») ∧ (a = 0 ↔ p = «rabbi-elazar-b-pedat») := by
  have d : «rabbi-shimon-b-lakish» ≠ «rabbi-elazar-b-pedat» := by decide
  rcases h.2 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simp [d,hn] <;> omega
  · simp [Ne.symm d]

end Talmud.StudyPartners
