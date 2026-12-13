import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 51b:9. A report attributed to Rabbi Abbahu or to a baraita distinguishes walkers from other diners. The conclusion requires sitting in every case.
MODEL: Count diners required to sit in the reported three positions. Do not resolve the alternate attribution.
-/
namespace Talmud.GracePosture
open Catalog

def test (v : Person) (_walking standing reclining : Nat) := if v=«rabbi-abahu» then standing+reclining else 0

theorem correction (w s r : Nat) :
    w+s+r-test «rabbi-abahu» w s r=w ∧ (test «rabbi-abahu» w s r=w+s+r ↔ w=0) := by
  simp [test] at * <;> omega

theorem majority (w s r : Nat) :
    w+s+r<2*test «rabbi-abahu» w s r ↔ w<s+r := by
  simp [test] at * <;> omega

end Talmud.GracePosture
