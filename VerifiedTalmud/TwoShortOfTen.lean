import VerifiedTalmud.Catalog

namespace Talmud.TwoShortOfTen
open Catalog

/- SOURCE: Berakhot 47b:15–16.
MODELING: Use Rabbi Yehoshua ben Levi's allowance for one supplementary participant and the reported answer to the objection from Rabbi Eliezer. Count a newly freed participant as regular. Assume exactly ten in the reconstruction. -/

def completion (p : Person) (initial : Nat) (freed : Nat) (adjuncts : Nat) := p=«rabbi-yehoshua-b-levi» ∧ adjuncts≤1 ∧ initial+freed+adjuncts=10

def reported (p : Person) (initial : Nat) (freed : Nat) := p=Person.eliezer ∧ initial+2=10 ∧ freed=1

theorem necessarySupplement (initial : Nat) (freed : Nat) (adjuncts : Nat) : completion «rabbi-yehoshua-b-levi» initial freed adjuncts → reported Person.eliezer initial freed → adjuncts=1 ∧ initial+freed=9 := by
  unfold completion reported at *
  grind

theorem minimumRelease (initial : Nat) (freed : Nat) (adjuncts : Nat) : completion «rabbi-yehoshua-b-levi» initial freed adjuncts → initial+2=10 → 1≤freed ∧ freed≤2 := by
  unfold completion at *
  grind

end Talmud.TwoShortOfTen
