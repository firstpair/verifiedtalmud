import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 6:5:2. Jonathan ben Hali transmits a general statement followed by an anecdote concerning one ox.
MODEL: Hold the report’s circumstances fixed. Even granting that the observed animal met the criterion, test the logical reach of the example.
-/
namespace Talmud.ObservationScope
open Catalog

def claim (reporter : Person) (sound : Nat → Prop) :=
  reporter=«rebbi-jonathan-b-hali» ∧ ∀ i, sound i

theorem gap (p : Nat → Prop) (observed : p 0) :
    ¬claim «rebbi-jonathan-b-hali» p ↔ ∃ i, 0<i ∧ ¬p i := by
  simp [claim]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,Nat.pos_of_ne_zero (by intro e; subst i; contradiction),h⟩
  · rintro ⟨i,_,h⟩; exact ⟨i,h⟩

theorem finiteLimit (n : Nat) :
    ∃ p : Nat → Prop, (∀ i, i≤n → p i) ∧ ¬claim «rebbi-jonathan-b-hali» p := by
  refine ⟨fun i => i≤n, fun i h => h, fun h => ?_⟩
  have bad := h.2 (n+1)
  omega

end Talmud.ObservationScope
