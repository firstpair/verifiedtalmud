import VerifiedTalmud.Catalog

namespace Talmud.RoofCarry
open Catalog

/- SOURCE: Eruvin 89b:1–4.
MODELING: Within a single roof compare Shmuel’s whole-roof reading with the four-cubit limit under Rav. A route crossing two roofs is excluded even at two cubits on each. Hold the passage’s roof conditions fixed. -/

def fits (p : Person) (width first second : Nat) :=
  first+second≤width ∧ (first=0 ∨ second=0) ∧ (p=«shmuel-(amora)» ∨ first+second≤4)

theorem witness (w : Nat) : (∃ n, fits «shmuel-(amora)» w n 0 ∧ ¬fits rav w n 0) ↔ 4<w := by
  have h : rav ≠ «shmuel-(amora)» := by decide
  unfold fits
  constructor
  · rintro ⟨n,h⟩; grind
  · intro k; exact ⟨5,by grind⟩

theorem splitRoute (w : Nat) (h : 4≤w) : fits «shmuel-(amora)» w 4 0 ∧ fits rav w 4 0 ∧ ¬fits «shmuel-(amora)» w 2 2 ∧ ¬fits rav w 2 2 := by
  unfold fits at *
  grind

end Talmud.RoofCarry
