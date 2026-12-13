import VerifiedTalmud.Catalog

namespace Talmud.UnassignedNests
open Catalog

/- SOURCE: Meilah 11a:8–10.
MODELING: The question is whether a possible use defeats the argument for misuse. Rava tests whether that use also serves the designated obligation. No permission to benefit is inferred. -/

def possible (p : Person) (fit : Nat → Prop) :=
  p = «rabbi-shimon-b-lakish» ∧ ∃ i, fit i

def responsive (p : Person) (fit due : Nat → Prop) :=
  p = rava ∧ ∃ i, fit i ∧ due i

theorem gap (f d : Nat → Prop) :
    (possible «rabbi-shimon-b-lakish» f ∧ ¬ responsive rava f d) ↔
    (∃ i, f i) ∧ ∀ i, f i → ¬ d i := by
  simp [possible, responsive]

theorem oneWitness (f d : Nat → Prop) (h : ∀ i, f i → d i) :
    possible «rabbi-shimon-b-lakish» f ↔ responsive rava f d := by
  constructor
  · rintro ⟨_,i,hi⟩
    exact ⟨rfl,i,hi,h i hi⟩
  · rintro ⟨_,i,hi,_⟩
    exact ⟨rfl,i,hi⟩

end Talmud.UnassignedNests
