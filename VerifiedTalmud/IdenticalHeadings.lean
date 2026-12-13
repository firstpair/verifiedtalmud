import VerifiedTalmud.Catalog

namespace Talmud.IdenticalHeadings
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 1:1:3.
MODELING: Use the first count comparison reported in Yohanan’s name. Add independent complete instances of either four-case heading. This does not count events under one lapse of awareness and does not settle the other attribution proposed in the passage. -/

def total (p : Person) (oaths signs : Nat) :=
  if p = «rabbi-yochanan-b-napacha» then 4*oaths + 2*signs else 0

theorem bounds (a b : Nat) :
    2*(a+b) ≤ total «rabbi-yochanan-b-napacha» a b ∧
    total «rabbi-yochanan-b-napacha» a b ≤ 4*(a+b) := by
  simp [total]
  <;> omega

theorem inverse (n k : Nat) :
    (∃ a b, a+b=n ∧ total «rabbi-yochanan-b-napacha» a b=k) ↔
      2*n ≤ k ∧ k ≤ 4*n ∧ k%2 = 0 := by
  simp only [total,eq_self,ite_true]
  constructor
  · rintro ⟨_,_,_,_⟩
    omega
  · intro h
    exact ⟨k/2-n,2*n-k/2,by omega⟩

theorem reconstruct (a b c d : Nat) (n : a+b=c+d) :
    total «rabbi-yochanan-b-napacha» a b = total «rabbi-yochanan-b-napacha» c d
    ↔ a = c ∧ b = d := by
  simp [total]
  <;> omega

end Talmud.IdenticalHeadings
