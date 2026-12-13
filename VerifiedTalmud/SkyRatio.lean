import VerifiedTalmud.DayJourney
/-! Pesachim 94a:4–7. Reconstruct two arguments about the firmament.
These are proportion tests inside the reported cosmology. The text
supplies fractions but does not formally state their denominators.
MODEL: compare daylight only against a full forty-mil day. -/
namespace Talmud.SkyRatio
open Catalog DayJourney

def fraction (p : Person) (base : Nat) :=
  ∃ e h, split p e h ∧ (base = 2*h ∨ base = 2*h+2*e) ∧
    ((p = rava ∧ 6*e = base) ∨ (p = «rabbi-yehudah-b-ilai» ∧ 10*e = base))

theorem denominator (d : Nat) :
    (fraction rava d ↔ d = 30) ∧
    (fraction «rabbi-yehudah-b-ilai» d ↔ d = 40) := by
  simp only [fraction,(readings _ _).2.1,(readings _ _).1,(readings _ _).2.2]
  simp [and_assoc,rava,«rabbi-yehudah-b-ilai»]; omega

theorem no_common_base : ¬ ∃ d, fraction rava d ∧ fraction «rabbi-yehudah-b-ilai» d := by
  simp only [(denominator _).1,(denominator _).2]
  omega

theorem same_convention (r e j f : Nat) (a : split rava e r) (b : split «rabbi-yehudah-b-ilai» f j) :
    2*e+2*r = 8*e ∧ 2*j = 8*f ∧ 6*e = 2*r ∧ 10*f = 2*j+2*f := by
  rw [(readings _ _).2.1,(readings _ _).1] at a
  rw [(readings _ _).2.2] at b
  omega

def proportional (p : Person) (width depth : Nat) :=
  ∃ e h d, split p e h ∧ fraction p d ∧ d*depth = e*width

theorem law (w t : Nat) :
    (proportional rava w t ↔ w = 6*t) ∧
    (proportional «rabbi-yehudah-b-ilai» w t ↔ w = 10*t) := by
  simp only [proportional,(denominator _).1,(denominator _).2,
    (readings _ _).2.1,(readings _ _).1,(readings _ _).2.2]
  simp [and_assoc]; omega

theorem reconstruct (t : Nat) : proportional rava 6000 t ↔ t = 1000 := by
  rw [(law _ _).1]; omega

theorem rescale (w x y : Nat) (a : proportional rava w x)
    (b : proportional «rabbi-yehudah-b-ilai» w y) :
    ∃ k, w = 30*k ∧ x = 5*k ∧ y = 3*k := by
  rw [(law _ _).1] at a
  rw [(law _ _).2] at b
  exact ⟨w/30, by omega⟩

theorem positive (w x y : Nat) (hw : 0 < w)
    (a : proportional rava w x) (b : proportional «rabbi-yehudah-b-ilai» w y) :
    y < x ∧ 5*(x-y) = 2*x := by
  obtain ⟨k,h⟩ := rescale w x y a b
  omega

end Talmud.SkyRatio
