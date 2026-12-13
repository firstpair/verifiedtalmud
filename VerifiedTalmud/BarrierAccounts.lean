import VerifiedTalmud.Catalog

namespace Talmud.BarrierAccounts
open Catalog

/- SOURCE: Bava Metzia 103b:10.
MODELING: Use Yosef’s distinction between essential barrier work and extra guarding in a sharecropping contract. Count nonnegative expenditures in each category, disregarding unrelated tools. -/

def shares (p : Person) (base extra owner tenant : Nat) :=
 p=«rav-yosef-b-chiyya» ∧ owner=base ∧ tenant=extra

theorem move (b e k x y u v : Nat) (h : shares «rav-yosef-b-chiyya» b (e+k) x y) (j : shares «rav-yosef-b-chiyya» (b+k) e u v) : u=x+k ∧ y=v+k ∧ x+y=u+v := by
  unfold shares at *
  grind

theorem majority (b e x y : Nat) (h : shares «rav-yosef-b-chiyya» b e x y) : x+y<2*y ↔ b<e := by
  unfold shares at *
  grind

end Talmud.BarrierAccounts
