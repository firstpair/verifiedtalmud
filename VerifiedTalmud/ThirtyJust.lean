import VerifiedTalmud.Catalog

namespace Talmud.ThirtyJust
open Catalog
set_option autoImplicit false

/- Two-location abstraction, under the interpretation about the just. -/
def minimum (standard : Person) (land babel : Nat) :=
  standard = «abraham» ∧ 30 ≤ land + babel

theorem floor (a b : Nat) (h : minimum «abraham» a b) :
    (a > b → a ≥ 16) ∧ (b > a → b ≥ 16) ∧ (a = b → a ≥ 15) := by
  have := h.2
  omega

theorem majority_ambiguous (a : Nat) :
    (∃ b c, minimum «abraham» a b ∧ minimum «abraham» a c ∧ b < a ∧ a < c)
    ↔ a ≥ 16 := by
  constructor
  · rintro ⟨b,c,h,_,hb,_⟩
    exact (floor a b h).1 hb
  · intro h
    exact ⟨a-1,a+1,⟨rfl,by omega⟩,⟨rfl,by omega⟩,by omega⟩

theorem shift (a b k : Nat) (h : minimum «abraham» a b) (hk : k ≤ b) :
    minimum «abraham» (a+k) (b-k) ∧
    (a+k > b-k ↔ a+2*k > b) := by
  have := h.2
  exact ⟨⟨rfl,by omega⟩,by omega⟩

end Talmud.ThirtyJust
