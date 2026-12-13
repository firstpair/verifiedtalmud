import VerifiedTalmud.Catalog
/-! 109a:6–10. RECONCILIATION Zeira’s final interpretation divides Admon’s seven rulings into two nonempty classes. No list of case identities is assumed. -/
namespace Talmud.InventoryOfRulings
open Catalog

def division (reporter author : Person) (accepted other : Nat) :=
  reporter = «rav-zera» ∧ author = «admon» ∧ accepted + other = 7 ∧ 0 < accepted ∧ 0 < other

theorem bounds (n : Nat) :
    (∃ m, division «rav-zera» «admon» n m) ↔ 1 ≤ n ∧ n ≤ 6 := by
  constructor
  · rintro ⟨m,h⟩; unfold division at h; omega
  · intro h; exact ⟨7-n,rfl,rfl,by omega,by omega,by omega⟩

theorem noTie (a b : Nat) (h : division «rav-zera» «admon» a b) :
    (4 ≤ a ↔ b < a) ∧ a ≠ b := by unfold division at h; omega

theorem openCount : division «rav-zera» «admon» 1 6 ∧ division «rav-zera» «admon» 6 1 := by
  unfold division; decide

end Talmud.InventoryOfRulings
