import VerifiedTalmud.Catalog

namespace Talmud.MeasuredMidpoint
open Catalog
set_option autoImplicit false

/-! SOURCE Rav's four cubits. MODEL a point strictly within each
zone on the line segment, ignoring priority of arrival. -/
def near (p : Person) (unit distance : Nat) := p = «rav» ∧ distance < 4*unit

theorem overlap (u d : Nat) :
    (∃ x, x ≤ d ∧ near «rav» u x ∧ near «rav» u (d-x)) ↔ d+1 < 8*u := by
  simp only [near,true_and]
  constructor
  · rintro ⟨x,k⟩
    omega
  · intro h
    exact ⟨d+1-4*u,by omega⟩

theorem touching (u x : Nat) (h : x ≤ 8*u) :
    (¬near «rav» u x ∧ ¬near «rav» u (8*u-x)) ↔ x = 4*u := by
  simp [near]
  omega

theorem finite_document (u a b : Nat) (k : b ≤ 8*u) :
    (near «rav» u a ∧ near «rav» u (8*u-b)) ↔ a < 4*u ∧ 4*u < b := by
  simp [near]
  omega

end Talmud.MeasuredMidpoint
