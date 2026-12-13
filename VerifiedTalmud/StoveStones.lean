import VerifiedTalmud.Catalog
/-! 3:1:4. Compare the reported service and the corrected arrangement, with the three supports treated as a particular recipe. -/
namespace Talmud.StoveStones
open Catalog

def procedure (p : Person) (cleared : Prop) (supports : Nat) :=
  cleared ∧ ((p = «rebbi-joshua-b-the-circumciser» ∧ supports = 0) ∨ (p = «rav-zera» ∧ supports = 3))

theorem correction (c : Prop) (n : Nat) :
    procedure «rebbi-joshua-b-the-circumciser» c n ↔ procedure «rav-zera» c (n + 3) := by
  have h : «rebbi-joshua-b-the-circumciser» ≠ «rav-zera» := by decide
  simp [procedure,h,Ne.symm h]

theorem commonStep (p : Person) (n : Nat) : ¬ procedure p False n := by
  simp [procedure]

end Talmud.StoveStones
