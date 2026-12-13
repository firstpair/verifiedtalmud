import VerifiedTalmud.Catalog
/-! 9:3:1–2. Model the two points of measurement on a line. Use distance between the two points as the unit interval length d. -/
namespace Talmud.MeasurementBaseline
open Catalog

def atPoint (p : Person) (left right d : Nat) :=
  if p = «rabbi-eliezer-b-hyrcanus» then (left,right+d) else (left+d,right)
def nearer (t : Nat × Nat) := t.1 < t.2
theorem reversal (l r d : Nat) :
    (nearer (atPoint «rabbi-eliezer-b-hyrcanus» l r d) ∧ ¬ nearer (atPoint «rabbi-akiva» l r d)) ↔
    l < r+d ∧ r ≤ l+d := by
  have h : «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  simp [nearer,atPoint,h]
theorem invariant (l r d : Nat) :
    (atPoint «rabbi-eliezer-b-hyrcanus» l r d).1 + (atPoint «rabbi-eliezer-b-hyrcanus» l r d).2 =
    (atPoint «rabbi-akiva» l r d).1 + (atPoint «rabbi-akiva» l r d).2 := by
  have h : «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  simp [atPoint,h]; omega

end Talmud.MeasurementBaseline
