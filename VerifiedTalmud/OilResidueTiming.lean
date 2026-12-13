import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 40b:13-14. Rabbi Yehuda’s statement about a log and a half of lees is distinguished by the season of purchase.
MODEL: Take Nisan delivery throughout. Use half-log units. Compare three half-units of lees alone for Nisan purchase to that allowance plus separate residue on the Tishrei reading.
-/
namespace Talmud.OilResidueTiming
open Catalog

def test (v : Person) (t : Prop) (x y : Nat) := v=«rabbi-yehudah-b-ilai» ∧ ((t ∧ y=3+x ∨ ¬t ∧ y=3))

theorem criterion (x y : Nat) :
    test «rabbi-yehudah-b-ilai» True x y ∧ test «rabbi-yehudah-b-ilai» False x y ↔ x=0 ∧ y=3 := by
  simp [test] at * <;> grind

theorem boundary (x y z : Nat) (q : test «rabbi-yehudah-b-ilai» True x y) (h : test «rabbi-yehudah-b-ilai» False x z) :
    z≤y ∧ y-z=x := by
  simp [test] at * <;> grind

end Talmud.OilResidueTiming
