import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 69b:1-2. Meir allows immediate drinking after future designation of two, ten and nine log. Judah, Yose and Shimon forbid it.
MODEL: Use the English hundred-log example as the unit batch. Test physical capacity to honor the designation, without deriving permission from capacity.
-/
namespace Talmud.SamaritanVolumes
open Catalog

def feasible (v : Person) (batches drunk : Nat) :=
  v=«rabbi-meir» ∧ drunk+2*batches+10*batches+9*batches≤100*batches

theorem capacity (n x : Nat) :
    feasible «rabbi-meir» n x ↔ x≤79*n := by
  simp [feasible]; omega

theorem pool (n m x y : Nat) (a : feasible «rabbi-meir» n x) (b : feasible «rabbi-meir» m y) :
    x+y=79*(n+m) ↔ x=79*n ∧ y=79*m := by
  rw [capacity] at a b; omega

end Talmud.SamaritanVolumes
