import VerifiedTalmud.Catalog

namespace Talmud.GardenThreshold
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 11:5:1.
MODELING: Measure the disputed residual garden in quarter-qab sowing units, with an arbitrary positive number of ticks per quarter. Compare the half-qab and Akiva’s quarter-qab minimum. Keep the nine-qab field threshold independent of that dispute. -/

def enough (p : Person) (garden : Bool) (scale size : Nat) :=
  (if garden then (if p=Person.akiva then scale else 2*scale) else 36*scale) ≤ size

theorem interval (s n : Nat) :
    (enough Person.akiva true s n ∧ ¬enough «rabban-shimon-b-gamliel-(ii)» true s n) ↔
    s≤n ∧ n<2*s := by
  have ne : «rabban-shimon-b-gamliel-(ii)» ≠ Person.akiva := by decide
  simp [enough,ne]

theorem field (s n : Nat) (h : enough Person.akiva false s n) :
    enough «rabban-shimon-b-gamliel-(ii)» true s n ∧ enough Person.akiva true s n := by
  have ne : «rabban-shimon-b-gamliel-(ii)» ≠ Person.akiva := by decide
  simp [enough,ne] at *
  omega

theorem gapSize (s n : Nat) (lo : enough Person.akiva true s n) (x : Nat) :
    enough «rabban-shimon-b-gamliel-(ii)» true s (n+x) ↔ 2*s-n≤x ∧ s≤n := by
  have ne : «rabban-shimon-b-gamliel-(ii)» ≠ Person.akiva := by decide
  simp [enough,ne] at *
  omega

end Talmud.GardenThreshold
