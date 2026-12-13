import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 4:2:6. Resh Lakish answers Jacob bar Idi by the absence of an explicit declaration. Compare 4:2:3 on the original report from Abba Cohen bar Delaiah.
MODEL: Only acquisition through the four cubits is tested. Distance is nonnegative, in integral subunits. Exact boundary inclusion is a stated convention.
-/
namespace Talmud.FourCubitClaim
open Catalog

def takes (v : Person) (declared : Prop) (distance unit : Nat) :=
  distance ≤ 4*unit ∧ (v = «abba-cohen-b-delaiah» ∨ declared)

theorem gap (d u : Nat) (p : Prop) :
    (takes «abba-cohen-b-delaiah» p d u ∧ ¬ takes «rabbi-shimon-b-lakish» p d u)
    ↔ d ≤ 4*u ∧ ¬ p := by
  simp [takes, «abba-cohen-b-delaiah», «rabbi-shimon-b-lakish»]
  grind

theorem twoClaimants (p q : Prop) (x y u : Nat) (a : x ≤ 4*u) (b : y ≤ 4*u) :
    (¬ takes «rabbi-shimon-b-lakish» p x u ∧ ¬ takes «rabbi-shimon-b-lakish» q y u)
    ↔ ¬ p ∧ ¬ q := by
  simp [takes,a,b, «abba-cohen-b-delaiah», «rabbi-shimon-b-lakish»]

theorem overlap (p q : Prop) (u separation : Nat) :
    (∃ x y, x+y = separation ∧ takes «rabbi-shimon-b-lakish» p x u ∧
      takes «rabbi-shimon-b-lakish» q y u) ↔ p ∧ q ∧ separation ≤ 8*u := by
  simp only [takes]
  have h : «rabbi-shimon-b-lakish» ≠ «abba-cohen-b-delaiah» := by
    simp [«rabbi-shimon-b-lakish», «abba-cohen-b-delaiah»]
  simp only [h, false_or]
  constructor
  · rintro ⟨x,y,hx,⟨a,b⟩,c,d⟩
    exact ⟨b,d,by omega⟩
  · rintro ⟨a,b,c⟩
    exact ⟨min separation (4*u),separation-4*u,by omega,⟨by omega,a⟩,by omega,b⟩

end Talmud.FourCubitClaim
