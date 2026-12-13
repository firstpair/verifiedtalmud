import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 36a:6. Rav's recollection at 36a:5 and the exception attributed to Rabbah son of Rava or Hillel son of Valles.
MODEL: In a strictly ranked panel index the side bench by zero and the senior end by n. Compare two complete orders extending the reported starting points.
-/
namespace Talmud.BenchOrder
open Catalog

def position (report : Person) (reverseOrder : Bool) (n rank : Nat) :=
  if report = «rabbi-hillel-b-rabbi-valles» ∧ reverseOrder then rank else n-rank

theorem fixed (n r : Nat) (h : r ≤ n) :
    position «rabbi-hillel-b-rabbi-valles» true n r =
      position «rabbi-hillel-b-rabbi-valles» false n r ↔ 2*r=n := by
  simp [position]; omega

def starts (judge : Person) (side : Bool) (n r : Nat) :=
  judge = «rav» ∧ position «rabbi-hillel-b-rabbi-valles» side n r = 0

theorem observation (n r : Nat) (junior : r < n) :
    (starts «rav» true n r ∧ ¬ starts «rav» false n r) ↔ r=0 := by
  simp [starts,position]; omega

end Talmud.BenchOrder
