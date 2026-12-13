import VerifiedTalmud.Catalog
/-! 57a:12–13. COMPARISON Compare the baraita with the report of Shmuel. Use completed months from the stated change of status. Model only the specific additional restriction. -/
namespace Talmud.WineDelay
open Catalog

def additional (p : Option Person) (measure : Person) (months : Nat) :=
  p = some «shmuel-(amora)» ∧ measure = «rabbi-yehoshua-b-levi» ∧ months < 12

theorem duration (n : Nat) :
    (additional (some «shmuel-(amora)») «rabbi-yehoshua-b-levi» n ↔ additional none «rabbi-yehoshua-b-levi» n) ↔ 12 ≤ n := by
  simp [additional]

theorem waitTime (n k : Nat) :
    ¬additional (some «shmuel-(amora)») «rabbi-yehoshua-b-levi» (n+k) ↔ 12-n ≤ k := by
  simp [additional]
  omega

end Talmud.WineDelay
