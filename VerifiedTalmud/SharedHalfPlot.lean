import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 2:5:3. Zeira's report of Yoḥanan's concession. Each outer half counts the middle half toward its own full measure.
MODEL: Each piece no larger than half a bet rova. Test whether both totals reach a full measure.
-/
namespace Talmud.SharedHalfPlot
open Catalog

def shared (v : Person) (l m r h : Nat) :=
  v=«rabbi-yochanan-b-napacha» ∧ l+m ≥ 2*h ∧ m+r ≥ 2*h

theorem rigid (l m r h : Nat) (a : l≤h) (b : m≤h) (c : r≤h) :
    shared «rabbi-yochanan-b-napacha» l m r h ↔ l=h ∧ m=h ∧ r=h := by
  simp [shared]; omega

theorem deficit (l m r h : Nat) (u : h>0) (t : l+m+r=3*h)
    (ok : shared «rabbi-yochanan-b-napacha» l m r h) :
    m ≥ h ∧ l+m+r < 2*h+2*h := by
  simp [shared] at ok; omega

end Talmud.SharedHalfPlot
