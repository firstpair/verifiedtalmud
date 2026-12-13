import VerifiedTalmud.Catalog

namespace Talmud.WrittenAndOralMeasures
open Catalog

/- SOURCE: Jerusalem Talmud Peah 2:4:4.
MODELING: Test the numerical proposal alongside the ensuing preference for oral exposition as distinct comparisons, not necessarily simultaneous assertions. Use ordered scores solely for the thought experiment. -/

def quantity (written : Nat) (oral : Nat) := oral<written

def priority (p : Person) (esteemW : Nat) (esteemO : Nat) := p=«rav-zera» ∧ esteemW<esteemO

theorem countCannotDeterminePreference (written : Nat) (oral : Nat) (esteemW : Nat) (esteemO : Nat) : quantity written oral → priority «rav-zera» esteemW esteemO → ¬(oral≤written → esteemO≤esteemW) := by
  unfold quantity priority at *
  grind

theorem competingEvaluations (written : Nat) (oral : Nat) (esteemW : Nat) (esteemO : Nat) : quantity written oral → priority «rav-zera» esteemW esteemO → (written+esteemW<oral+esteemO ↔ written-oral<esteemO-esteemW) := by
  unfold quantity priority at *
  grind

end Talmud.WrittenAndOralMeasures
