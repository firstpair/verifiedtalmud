import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 4:4:5. Judah bar Pazi reports Bar Delaia's two-light case.
MODEL: impose Hinena's requirement of need for both. Count independent
pairs, one original wick per pair, without reusing lights.
-/
namespace Talmud.WickPair
open Catalog

def feasible (reporter : Person) (pairs stock need : Nat) :=
  reporter = «rabbi-yehudah-b-pazi» ∧ pairs ≤ stock ∧ 2*pairs ≤ need

theorem capacity (s n k : Nat) :
    feasible «rabbi-yehudah-b-pazi» k s n ↔ k ≤ min s (n/2) := by
  simp [feasible]
  omega

theorem exactSupply (s n : Nat) :
    (∃ k, feasible «rabbi-yehudah-b-pazi» k s n ∧ 2*k=n) ↔ n%2=0 ∧ n≤2*s := by
  simp [feasible]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨n/2,by omega⟩

theorem oneMore (s n k : Nat) (h : feasible «rabbi-yehudah-b-pazi» k s n) :
    ¬feasible «rabbi-yehudah-b-pazi» (k+1) s n ↔ k=s ∨ n-2*k≤1 := by
  simp [feasible] at *
  omega

end Talmud.WickPair
