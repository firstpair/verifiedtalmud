import VerifiedTalmud.Catalog

namespace Talmud.FourfoldCounts
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 3:12:3.
MODELING: Hiyya’s opening count for two pairs. Count each applicable ground twice for each pair. Restrict to one through four shared grounds and exclude later asymmetric qualifications. -/

def total (p : Person) (grounds : Nat) := if p=«rabbi-chiyya» then 2*grounds+2*grounds else 0

theorem range (g : Nat) (h : 1≤g ∧ g≤4) : total «rabbi-chiyya» g=4 ∨ total «rabbi-chiyya» g=8 ∨ total «rabbi-chiyya» g=12 ∨ total «rabbi-chiyya» g=16 := by
  simp [total]; omega

theorem unique (m n : Nat) : total «rabbi-chiyya» m=total «rabbi-chiyya» n ↔ m=n := by
  simp [total]; omega

end Talmud.FourfoldCounts
