import VerifiedTalmud.Catalog

namespace Talmud.CityCompression
open Catalog

/- SOURCE: Eruvin 60b:9–10.
MODELING: For Joshua ben Levi count a fully reachable town as four cubits and a partially reached one by literal length. Assume the town spans at least four cubits along the route. This tests the discontinuity questioned by Idi. -/

def reach (p : Person) (width budget : Nat) :=
  if p=«rabbi-yehoshua-b-levi» ∧ width≤budget then width+(budget-4) else budget

theorem jump (w : Nat) (h : 4≤w) : reach «rabbi-yehoshua-b-levi» w w - reach «rabbi-yehoshua-b-levi» w (w-1) = w-3 := by
  have x : ¬w≤w-1 := by omega
  simp [reach,x] <;> omega

theorem gain (w b : Nat) (h : 4≤w) : b < reach «rabbi-yehoshua-b-levi» w b ↔ w≤b ∧ 4<w := by
  simp [reach]; split <;> omega

end Talmud.CityCompression
