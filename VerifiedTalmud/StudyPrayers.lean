import VerifiedTalmud.Catalog

namespace Talmud.StudyPrayers
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:2:1.
MODELING: Count one petition at each entrance and one thanksgiving on exit, assuming completed visits and at most one current visit. This describes Nehunya’s practice. -/

def record (p : Person) (entries exits total : Nat) :=
 p=«rabbi-nehunya-b-hakanah» ∧ exits ≤ entries ∧ entries ≤ exits+1 ∧ total=entries+exits

theorem exitCount (e x t : Nat) (h : record «rabbi-nehunya-b-hakanah» e x t) : t/2=x := by
  unfold record at *
  grind

theorem odd (e x t : Nat) (h : record «rabbi-nehunya-b-hakanah» e x t) : t%2=1 ↔ x<e := by
  unfold record at *
  grind

end Talmud.StudyPrayers
