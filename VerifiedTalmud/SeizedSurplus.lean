import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 9:3:1. Akiva directs excess detached produce to heirs and Tarfon to the weakest.
MODEL: Treat the weakest recipient as distinct from the heirs. Test only the excess following a valid seizure.
-/
namespace Talmud.SeizedSurplus
open Catalog

def heirs (v : Person) (held debt : Nat) :=
  if v=«rabbi-akiva» then held-debt else 0

theorem different (x d : Nat) :
    heirs «rabbi-akiva» x d ≠ heirs «rabbi-tarfon» x d ↔ d<x := by
  simp [heirs,«rabbi-akiva»,«rabbi-tarfon»]; omega

theorem conserve (x d : Nat) :
    min x d + heirs «rabbi-akiva» x d=x := by
  simp [heirs]; omega

end Talmud.SeizedSurplus
