import VerifiedTalmud.Catalog

namespace Talmud.HarvestVow
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 7:7:1–2.
MODELING: Apply Jacob bar Idi’s report of Yohanan to the continuing-seed question. Count completed harvests. -/

def released (r p : Person) (n : Nat) := r=«rabbi-yaakov-b-idi» ∧ p=«rabbi-yochanan-b-napacha» ∧ 4≤n

theorem edge (n : Nat) : ¬released «rabbi-yaakov-b-idi» «rabbi-yochanan-b-napacha» n ∧ released «rabbi-yaakov-b-idi» «rabbi-yochanan-b-napacha» (n+1) ↔ n=3 := by
  unfold released at *
  grind

theorem remaining (n k : Nat) : released «rabbi-yaakov-b-idi» «rabbi-yochanan-b-napacha» (n+k) ↔ 4-n≤k := by
  unfold released at *
  grind

end Talmud.HarvestVow
