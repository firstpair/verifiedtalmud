import VerifiedTalmud.TwilightSpan
/-! Shabbat 35a:1–3. Compare only the explicit basket sizes and
differentiate the practical answer from the general report.
MODEL: a monotone cutoff in whole kor is a proposed interpolation.
Write volume in se'a. The surplus is a third of the heaped total. -/
namespace Talmud.BasketCapacity
open Catalog

def evidence (p : Person) (allowed : Nat → Prop) :=
  (p = «rabbah-b-nachmani» ∧ allowed 2 ∧ ¬ allowed 3) ∨
  (p = «rav-yosef-b-chiyya» ∧ allowed 3 ∧ ¬ allowed 4)
def cutoff (p : Person) (n : Nat) := evidence p (fun size => size ≤ n)
def practical (student teacher : Person) (allowed : Nat → Prop) :=
  student = «abaye» ∧ teacher = «rabbah-b-nachmani» ∧ ¬ allowed 2

theorem interpolate (p : Person) (n : Nat) :
    cutoff p n ↔ (p = «rabbah-b-nachmani» ∧ n = 2) ∨ (p = «rav-yosef-b-chiyya» ∧ n = 3) := by
  unfold cutoff evidence; grind

theorem difference (r y n : Nat) (a : cutoff «rabbah-b-nachmani» r)
    (b : cutoff «rav-yosef-b-chiyya» y) : (n ≤ y ∧ ¬ n ≤ r) ↔ n = 3 := by
  simp [interpolate,show «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» by decide,
    show «rav-yosef-b-chiyya» ≠ «rabbah-b-nachmani» by decide] at a b
  omega

theorem opposite (r y mil : Nat) (a : cutoff «rabbah-b-nachmani» r)
    (b : cutoff «rav-yosef-b-chiyya» y) (x : TwilightSpan.Sky)
    (h : TwilightSpan.fits mil x) (k : 0 < mil) :
    r < y ∧ x.fading < x.red + x.fading := by
  have e := (difference r y 3 a b).mpr rfl
  have := (TwilightSpan.solve mil x).mp h; omega

theorem two_answers (f : Nat → Prop) (e : evidence «rabbah-b-nachmani» f) :
    ¬ practical «abaye» «rabbah-b-nachmani» f := by
  simp [evidence,show «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» by decide] at e
  exact fun h => h.2.2 e.1

theorem no_extension (p : Person) (n : Nat) (h : cutoff p n) :
    ¬ practical «abaye» «rabbah-b-nachmani» (fun size => size ≤ n) := by
  rw [interpolate] at h
  simp [practical]; omega

def proportion (p : Person) (liquid dry : Nat) :=
  p = «abaye» ∧ liquid ≤ dry ∧ 3*(dry-liquid) = dry

theorem ratio (l d : Nat) :
    proportion «abaye» l d ↔ 3*l = 2*d := by simp [proportion]; omega

theorem denominator (l d : Nat) (hl : 0 < l) (h : proportion «abaye» l d) :
    2*(d-l) = l ∧ 3*(d-l) ≠ l := by
  rw [ratio] at h; omega

theorem reported (l d : Nat) (h : l = 40 ∨ d = 60) :
    proportion «abaye» l d ↔ l = 40 ∧ d = 60 := by rw [ratio]; omega

theorem scale (l d : Nat) :
    proportion «abaye» l d ↔ ∃ unit, l = 2*unit ∧ d = 3*unit := by
  rw [ratio]
  constructor
  · intro h; exact ⟨d-l,by omega⟩
  · rintro ⟨_,h⟩; omega
end Talmud.BasketCapacity
