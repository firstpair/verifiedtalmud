import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 3:8:1. Meir and Judah use each of two measures uniformly, the sages use one for each substance. Section 4 notes a reversed tradition.
MODEL: Follow the Mishnah as printed, holding unrelated return conditions fixed.
-/
namespace Talmud.ReturnVolumes
open Catalog

def owes (v : Person) (vol olive egg : Nat) :=
  if v = «rabbi-meir» then olive ≤ vol else egg ≤ vol

def mixed (holy : Bool) (vol olive egg : Nat) :=
  if holy then olive ≤ vol else egg ≤ vol

theorem threshold (x a b : Nat) :
    (owes «rabbi-meir» x a b ∧ ¬ owes «rabbi-yehudah-b-ilai» x a b) ↔
      a≤x ∧ x<b := by
  simp [owes, «rabbi-meir», «rabbi-yehudah-b-ilai»]

theorem separatesBoth (x a b : Nat) :
    ((∃ k, mixed k x a b ∧ ¬ owes «rabbi-yehudah-b-ilai» x a b) ∧
     (∃ k, owes «rabbi-meir» x a b ∧ ¬ mixed k x a b)) ↔ a≤x ∧ x<b := by
  simp [mixed, owes, «rabbi-meir», «rabbi-yehudah-b-ilai», Bool.exists_bool]; omega

end Talmud.ReturnVolumes
