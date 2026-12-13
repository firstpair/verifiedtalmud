import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 71b:2-3. Divorce as silence or confirmation is tested by remarriage on the hearing day.
MODEL: Treat two prior proposals symmetrically, with no independent impediments. Keep the dilemma open.
-/
namespace Talmud.SameDayRestoration
open Catalog

def possible (silence : Prop) (hear divorce returnDay : Nat) := silence ∧ hear≤divorce ∧ divorce≤returnDay ∧ returnDay=hear

theorem criterion (h d r : Nat) :
    (possible True h d r ∧ ¬possible False h d r) ↔ d=h ∧ r=h := by
  simp [possible] at * <;> grind

theorem boundary (s : Prop) (h d r k : Nat) (x : possible s h d r) :
    possible s h d (r+k) ↔ k=0 := by
  simp [possible] at * <;> grind

end Talmud.SameDayRestoration
