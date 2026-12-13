import VerifiedTalmud.Catalog

namespace Talmud.ForeignFifth
open Catalog
set_option autoImplicit false

def exempt (p : Person) (amount : Nat) := p = «shimon-bar-yochai» ∧ amount = 0

theorem five_part (base extra : Nat)
    (gross : 5 * extra = base + extra) :
    exempt «shimon-bar-yochai» extra ↔ base = 0 := by
  simp [exempt]
  omega

theorem exact_units (base : Nat) :
    (∃ extra, 5 * extra = base + extra ∧ ¬exempt «shimon-bar-yochai» extra) ↔
    base % 4 = 0 ∧ 0 < base := by
  simp only [exempt,true_and]
  constructor
  · rintro ⟨x,h,g⟩
    omega
  · intro h
    exact ⟨base/4,by omega,by omega⟩

end Talmud.ForeignFifth
