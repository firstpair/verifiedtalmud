import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 44b:11-14. Rav Ḥisda identifies the two-kav report with Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka. Rav Ashi proposes different units for Rabbi Yose.
MODEL: Assume a full transfer except for overflow. Use the English conversion of the desert se’a into five Jerusalem kav.
-/
namespace Talmud.CoalPanReconstructions
open Catalog

def pans (v : Person) (start kept : Nat) :=
  if v=«rav-chisda» then start=4 ∧ kept=2 else start=5 ∧ kept=3

theorem inverse (a b : Nat) :
    (pans «rav-chisda» a b ∨ pans «rav-ashi» a b) ↔ a=b+2 ∧ 2≤b ∧ b≤3 := by
  simp [pans,«rav-chisda»,«rav-ashi»]; omega

theorem ambiguity (a b c d : Nat) (h : pans «rav-chisda» a b) (k : pans «rav-ashi» c d) :
    a-b=c-d ∧ a+1=c ∧ b+1=d ∧ 2*b=a ∧ 2*d>c := by
  simp [pans,«rav-chisda»,«rav-ashi»] at *; omega

end Talmud.CoalPanReconstructions
