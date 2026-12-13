import VerifiedTalmud.Catalog

namespace Talmud.SpinnersReport
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 6:1:1.
MODELING: Represent report and public discussion by their first occurrence times, assuming both occur and discussion is itself a report. Hold the preliminary circumstances fixed. -/

def due (p : Person) (heard talked now : Nat) :=
  (if p=Person.eliezer then heard else talked) ≤ now

theorem gap (a b t : Nat) : (due Person.eliezer a b t ∧ ¬due «rabbi-yehoshua-b-hananyah» a b t) ↔ a≤t ∧ t<b := by
  have h : «rabbi-yehoshua-b-hananyah» ≠ Person.eliezer := by decide
  simp [due,h]

theorem same (a b : Nat) : (∀ t, due Person.eliezer a b t ↔ due «rabbi-yehoshua-b-hananyah» a b t) ↔ a=b := by
  have h : «rabbi-yehoshua-b-hananyah» ≠ Person.eliezer := by decide
  simp [due,h]
  constructor
  · intro f; have x := f a; have y := f b; omega
  · intro x t; omega

end Talmud.SpinnersReport
