import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 2:2:1-3. Ze‘ira explains movement as distinguishing the beacon from a star. Yose asks about two directions of movement.
MODEL: Model a star as lacking both deliberate back-and-forth signals. Test what can be inferred if an observer records only one axis. No astronomical assertion.
-/
namespace Talmud.BeaconRecognition
open Catalog

def distinguished (v : Person) (vertical horizontal : Prop) :=
  v=«rav-zera» ∧ ¬(¬vertical ∧ ¬horizontal)

theorem loss (u h : Prop) :
    distinguished «rav-zera» u h ∧ ¬distinguished «rav-zera» u False ↔ h ∧ ¬u := by
  simp [distinguished] <;> grind

theorem robust (u h : Prop) :
    distinguished «rav-zera» u False ∧ distinguished «rav-zera» False h ↔ u ∧ h := by
  simp [distinguished]

end Talmud.BeaconRecognition
