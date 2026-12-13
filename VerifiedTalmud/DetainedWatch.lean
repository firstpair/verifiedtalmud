import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 18a:1-6. Rava’s reconstruction gives the High Priest four with a detained watch and five otherwise, raising a difficulty for Rebbi’s ‘always five’.
MODEL: Count weekly distributions under the reconstruction. Retain the two-loaf door payment without assigning it to a watch. No resolution of the textual objection.
-/
namespace Talmud.DetainedWatch
open Catalog

def total (v : Person) (ordinary detained : Nat) :=
  5*ordinary + (if v=«rava» then 4 else 5)*detained

theorem gap (a b : Nat) :
    total «rabi» a b-total «rava» a b=b := by
  simp [total,«rabi»,«rava»]; omega

theorem identify (a b c d : Nat) (h : a+b=c+d) (e : total «rava» a b=total «rava» c d) :
    a=c ∧ b=d := by
  simp [total] at e; omega

end Talmud.DetainedWatch
