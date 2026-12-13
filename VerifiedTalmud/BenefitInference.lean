import VerifiedTalmud.Catalog
/-! Temurah 34a:14–15. SOURCE: two attempted inferences to permission.
MODEL: purity, cessation of liability for misuse, and permission to benefit
are distinct predicates. Test the anonymous replies by countermodels. -/
namespace Talmud.BenefitInference
open Catalog

structure Status where
  pure : Bool
  released : Bool
  benefit : Bool

def objection (p : Person) (s : Status) := p = «rav-pinehas» ∧ s.released = true
def reply (s : Status) := s.released = true ∧ s.benefit = false

theorem compatible (b : Bool) :
    ∃ s, s.pure = b ∧ objection «rav-pinehas» s ∧ reply s :=
  ⟨⟨b,true,false⟩,rfl,⟨rfl,rfl⟩,rfl,rfl⟩

theorem failure : ¬∀ s, objection «rav-pinehas» s → s.benefit = true := by
  intro h
  obtain ⟨s,_,a,b⟩ := compatible false
  exact Bool.false_ne_true (b.2.symm.trans (h s a))

theorem stronger : ¬∀ s : Status, s.pure = true → objection «rav-pinehas» s → s.benefit = true := by
  intro h
  obtain ⟨s,a,b,c⟩ := compatible true
  exact Bool.false_ne_true (c.2.symm.trans (h s a b))

theorem needed (s : Status) (h : objection «rav-pinehas» s) :
    ¬reply s ↔ s.benefit = true := by
  cases e : s.benefit <;> simp [reply,h.2,e]

end Talmud.BenefitInference
