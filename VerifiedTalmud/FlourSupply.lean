import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 57b:6. Rav Hoshaya invokes the Temple’s preferred flour rate in both market directions.
MODEL: Generalize three and four se’a per sela to integer rates. The larger quantity favors the Temple.
-/
namespace Talmud.FlourSupply
open Catalog

def test (v : Person) (agreed market : Nat) := if v=«rav-hoshaya» then max agreed market else agreed

theorem surcharge (a m : Nat) :
    test «rav-hoshaya» a m-a=m-a ∧ test «rav-hoshaya» a m-m=a-m := by
  simp [test] at * <;> omega

theorem roundTrip (a m n : Nat) :
    test «rav-hoshaya» (test «rav-hoshaya» a m) n=test «rav-hoshaya» a (test «rav-hoshaya» m n) := by
  simp [test] at * <;> omega

end Talmud.FlourSupply
