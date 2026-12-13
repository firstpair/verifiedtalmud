import VerifiedTalmud.Catalog

namespace Talmud.RoyalBowing
open Catalog
set_option autoImplicit false

/- Sample the royal posture at the start, middle and end of each
   blessing. Distinguish being bowed from initiating a fresh bow. -/
def boundary (reporter : Person) (bow : Nat → Bool) :=
  reporter = «rabbi-yitzhak-b-nahman» ∧
  ∀ k, bow (3*k) = true ∧ bow (3*k+2) = true

def throughout (reporter king : Person) (bow : Nat → Bool) :=
  reporter = «rabbi-simon» ∧ king = «king-solomon» ∧ ∀ i, bow i = true

theorem includes (b : Nat → Bool) (h : throughout «rabbi-simon» «king-solomon» b) :
    boundary «rabbi-yitzhak-b-nahman» b :=
  ⟨rfl,fun k => ⟨h.2.2 _,h.2.2 _⟩⟩

theorem not_converse :
    ∃ b, boundary «rabbi-yitzhak-b-nahman» b ∧
         ¬throughout «rabbi-simon» «king-solomon» b := by
  refine ⟨fun i => decide (i ≠ 1),⟨rfl,?_⟩,?_⟩
  · intro k; simp; omega
  · intro h
    have h1 := h.2.2 1
    simp at h1

/- The raised hands are a single observation. Eleazar's comment
   describes their relation to the whole building period. -/
def clean (reader king : Person) (stain : Nat → Bool) (last : Nat) :=
  reader = «rebbi-eleazar-b-rebbi-abuna» ∧ king = «king-solomon» ∧
    ∀ i, i ≤ last → stain i = false

theorem separate_questions (d : Nat) :
    (∀ s : Nat → Bool, s d = false →
       clean «rebbi-eleazar-b-rebbi-abuna» «king-solomon» s d) ↔ d = 0 := by
  constructor
  · intro h
    by_cases hd : d = 0
    · exact hd
    · have witness := h (fun i => decide (i = 0)) (by simp [hd])
      have h0 := witness.2.2 0 (Nat.zero_le d)
      simp at h0
  · rintro rfl s hs
    exact ⟨rfl,rfl,fun i hi => by simpa [show i = 0 by omega] using hs⟩

end Talmud.RoyalBowing
