import VerifiedTalmud.Catalog

namespace Talmud.CisternSurvival
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 16:4:1–2.
MODELING: Compare only the reported rules for open and enclosed water with the other assumptions fixed. Meir’s survival story is an explicit exception to a proposed factual certainty. Akiva endorses the Sages’ distinction. -/

def permit (p : Person) (enclosed : Prop) :=
  p=Person.akiva ∧ enclosed
def defeats (reporter : Person) (threshold : Nat) :=
  reporter=«rabbi-meir» ∧ threshold≤3

theorem split (e : Prop) :
    (permit Person.akiva e ∧ ¬permit «rabbi-meir» e) ↔ e := by
  have ne : «rabbi-meir» ≠ Person.akiva := by decide
  unfold permit
  grind

theorem pair (x y : Prop) :
    (permit Person.akiva x ↔ permit Person.akiva y) ↔ (x ↔ y) := by
  simp [permit]

theorem range (a b : Nat) (h : a≤b) :
    (∀ n, a≤n → n≤b → defeats «rabbi-meir» n) ↔ b≤3 := by
  constructor
  · intro f
    exact (f b h (Nat.le_refl _)).2
  · intro e n _ z
    exact ⟨rfl,Nat.le_trans z e⟩

end Talmud.CisternSurvival
