import VerifiedTalmud.Catalog

namespace Talmud.GleaningCountShift
open Catalog

/- SOURCE: Jerusalem Talmud Peah 6:4:1.
MODELING: Compare only the numerical screen for the listed gleanings. Generalize each school's adjoining included and excluded examples by downward closure on positive counts. -/

def hillelHouse (count : Nat) := 0<count ∧ count≤2

def shammaiHouse (count : Nat) := 0<count ∧ count≤3

theorem separatingCount (count : Nat) : ¬(hillelHouse count ↔ shammaiHouse count) ↔ count=3 := by
  unfold hillelHouse shammaiHouse at *
  grind

theorem oneMoreUnit (count : Nat) : 0<count → (hillelHouse count ↔ shammaiHouse (count+1)) := by
  unfold hillelHouse shammaiHouse at *
  grind

end Talmud.GleaningCountShift
