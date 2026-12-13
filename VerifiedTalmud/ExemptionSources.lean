import VerifiedTalmud.Catalog
/-! 4:5:2. DISPUTE A common pair of exemptions for a tame ox is derived with two different allocations of textual support. -/
namespace Talmud.ExemptionSources
open Catalog

inductive Payment where
  | halfRansom | slavePayment
  deriving DecidableEq
inductive Basis where
  | freeClause | ransomClause | verbalLink
  deriving DecidableEq
def route (p : Person) (k : Payment) (b : Basis) :=
  (p = «rabbi-eliezer-b-hyrcanus» ∧ b = (if k = .halfRansom then .freeClause else .ransomClause)) ∨
  (p = «rabbi-akiva» ∧ b = (if k = .slavePayment then .freeClause else .verbalLink))

theorem sameScope (k : Payment) : (∃ b, route «rabbi-eliezer-b-hyrcanus» k b) ∧ (∃ b, route «rabbi-akiva» k b) := by
  exact ⟨⟨_, Or.inl ⟨rfl,rfl⟩⟩,⟨_, Or.inr ⟨rfl,rfl⟩⟩⟩

theorem distinct (k : Payment) (a b : Basis) (ha : route «rabbi-eliezer-b-hyrcanus» k a) (hb : route «rabbi-akiva» k b) :
    a ≠ b := by
  have ne : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  cases k <;> simp [route,ne,Ne.symm ne] at ha hb <;> subst a <;> subst b <;> decide

theorem readBack (p : Person) (k : Payment) (h : route p k .freeClause) :
    p = «rabbi-akiva» ↔ k = .slavePayment := by
  have ne : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  cases k <;> simp [route] at h <;> simp [h,ne]

end Talmud.ExemptionSources
