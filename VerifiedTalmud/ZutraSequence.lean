import VerifiedTalmud.Catalog

namespace Talmud.ZutraSequence
open Catalog

/- SOURCE: Moed Katan 17a:19–20.
MODELING: Encode Mar Zutra’s four successive acts by ordered event indices. Status begins with the act and ends at release. No calendar duration or independent ruling is assumed. -/

def sequence (who : Person) (x y a b : Nat) :=
  who = «mar-zutra-the-pious» ∧ x < y ∧ y < a ∧ a < b
def active (start stop tick : Nat) := start ≤ tick ∧ tick < stop

theorem overlap {x y a b} (h : sequence «mar-zutra-the-pious» x y a b) (t : Nat) :
    active x a t ∧ active y b t ↔ y ≤ t ∧ t < a := by
  unfold sequence at h
  unfold active
  omega

theorem crossing {x y a b} (h : sequence «mar-zutra-the-pious» x y a b) :
    (active x a x ∧ ¬ active y b x) ∧ (active y b a ∧ ¬ active x a a) := by
  unfold sequence at h
  unfold active
  omega

theorem shortest (x b : Nat) :
    (∃ y a, sequence «mar-zutra-the-pious» x y a b) ↔ x+3 ≤ b := by
  constructor
  · rintro ⟨y,a,_,h⟩
    omega
  · intro h
    exact ⟨x+1,x+2,rfl,by omega⟩

end Talmud.ZutraSequence
