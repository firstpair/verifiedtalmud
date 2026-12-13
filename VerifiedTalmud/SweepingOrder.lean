import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:4:1-2. The schools disagree on the sequence of sweeping and washing. Hillel’s school invokes a discerning attendant who removes scraps.
MODEL: Count scraps exposed at washing after separate prior removal. Schools are collective, not personal attributions.
-/
namespace Talmud.SweepingOrder
open Catalog

def exposed (sweepFirst : Bool) (crumbs removed : Nat) := if sweepFirst then 0 else crumbs-removed

theorem equal (c r : Nat) :
    exposed true c r=exposed false c r ↔ c≤r := by
  simp [exposed] at * <;> omega

theorem residual (c r n : Nat) :
    exposed false c (r+n)=0 ↔ c-r≤n := by
  simp [exposed] at * <;> omega

end Talmud.SweepingOrder
