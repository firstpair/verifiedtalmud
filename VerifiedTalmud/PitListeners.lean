import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 27b:14. Rav Huna distinguishes the inside from the rim. Read with the sound-versus-echo test at :1.
MODEL: Collection of listeners in a single sounding. Inside listeners hear the direct note. Among rim listeners count those hearing only echo.
-/
namespace Talmud.PitListeners
open Catalog

def discharged (v : Person) (inside rim echo : Nat) :=
  if v=«rav-huna» then inside+(rim-echo) else 0

theorem bothReports (i r e : Nat) (h : e≤r) :
    (0<discharged «rav-huna» i r e ∧ discharged «rav-huna» i r e < i+r) ↔
    (0<e ∧ (0<i ∨ e<r)) := by
  simp [discharged]; omega

theorem recover (i r e : Nat) (h : e≤r) :
    i+r-discharged «rav-huna» i r e=e := by
  simp [discharged]; omega

end Talmud.PitListeners
