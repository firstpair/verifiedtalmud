import VerifiedTalmud.Catalog

namespace Talmud.FenceBreaks
open Catalog

/- SOURCE: Jerusalem Kilayim 4:2:1,3.
MODELING: Measure a single breach in whole cubits. Distinguish
the Mishnah’s inclusive gate threshold from the narrower result
reported in the field incident. Equality in the separate many-gap
majority test remains open. -/

def narrowed (reporter : Person) (width fill : Nat) :=
  reporter = «rabbi-yochanan-b-napacha» ∧ fill ≤ width ∧ width-fill < 10

theorem least (w f : Nat) :
    (narrowed «rabbi-yochanan-b-napacha» w f ∧
      ∀ g, g < f → ¬ narrowed «rabbi-yochanan-b-napacha» w g) ↔ f = w-9 := by
  constructor
  · rintro ⟨a,h⟩
    have k := h (f-1)
    simp [narrowed] at a k
    omega
  · rintro rfl
    refine ⟨⟨rfl,by omega,by omega⟩,?_⟩
    intro g hg u
    unfold narrowed at u
    omega

theorem stricter (w f : Nat) (h : f ≤ w) :
    (w-f ≤ 10 ∧ ¬ narrowed «rabbi-yochanan-b-napacha» w f) ↔ w = f+10 := by
  simp [narrowed,h]
  omega

def excess (via source : Person) (width : Nat) :=
  via = «rav-zera» ∧ source = «rabbi-shimon-b-lakish» ∧ 10 < width

theorem safeBound (w f : Nat)
    (h : narrowed «rabbi-yochanan-b-napacha» w f) :
    ¬ excess «rav-zera» «rabbi-shimon-b-lakish» (w-f) := by
  unfold narrowed at h
  simp [excess]
  omega

theorem majority (solid gaps repair : Nat) (h : repair ≤ gaps) :
    gaps-repair < solid+repair ↔ gaps < solid+2*repair := by omega

end Talmud.FenceBreaks
