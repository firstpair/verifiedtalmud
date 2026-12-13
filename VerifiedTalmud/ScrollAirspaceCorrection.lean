import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:3:4. Rabbi Yoḥanan reassigns the thread-clearance ruling from Rabbi Yehuda to Rabbi Meir in response to an apparent contradiction.
MODEL: Compare noncontact with exclusion of airspace below ten whole handbreadths using a positive number of units per handbreadth.
-/
namespace Talmud.ScrollAirspaceCorrection
open Catalog

def test (v : Person) (u h : Nat) := v=«rabbi-yehudah-b-ilai» ∧ 10*u≤h ∨ v=«rabbi-meir» ∧ 0<h

theorem criterion (u h : Nat) (q : u>0) :
    test «rabbi-yehudah-b-ilai» u h → test «rabbi-meir» u h := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

theorem boundary (u h : Nat) :
    test «rabbi-meir» u h ∧ ¬test «rabbi-yehudah-b-ilai» u h ↔ 1≤h ∧ h<10*u := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

end Talmud.ScrollAirspaceCorrection
