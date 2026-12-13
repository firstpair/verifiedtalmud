import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 17a:9. Rabba tests the school’s separate thresholds by filling a gap with disqualified material.
MODEL: Use interior adjacent strips, thresholds three and four handbreadths. This models the challenge before its answer.
-/
namespace Talmud.RoofGapParadox
open Catalog

def reversal (v : Person) (bad gap u : Nat) :=
  v=«rabbah-b-nachmani» ∧ bad<4*u ∧ gap<3*u ∧ 4*u≤bad+gap

theorem necessary (b g u : Nat) (h : reversal «rabbah-b-nachmani» b g u) :
    u<b ∧ 0<g ∧ b+g<7*u := by
  simp [reversal] at h; omega

theorem existsGap (b u : Nat) :
    (∃ g, reversal «rabbah-b-nachmani» b g u) ↔ u<b ∧ b<4*u := by
  constructor
  · rintro ⟨g,h⟩; simp [reversal] at h; omega
  · intro h; exact ⟨4*u-b,by simp [reversal]; omega⟩

end Talmud.RoofGapParadox
