import VerifiedTalmud.Catalog

namespace Talmud.BalconyGap
open Catalog
set_option autoImplicit false

/- Integer handbreadths, with "within three" taken strictly. -/
def dims (authority : Person) (height gap : Nat) :=
  authority = «rav-huna» ∧ 10 ≤ height ∧ gap < 3

theorem extensions (h g dh dg : Nat) (ok : dims «rav-huna» h g) :
    dims «rav-huna» (h+dh) (g+dg) ↔ dg < 3-g := by
  have := ok.2
  simp [dims]
  omega

theorem no_offset (h g : Nat) :
    (∃ extra, dims «rav-huna» (h+extra) g) ↔ g < 3 := by
  constructor
  · rintro ⟨_,ok⟩
    exact ok.2.2
  · intro hg
    exact ⟨10,rfl,by omega⟩

theorem downward (h g k : Nat) (hk : k ≤ g) :
    dims «rav-huna» (h+k) (g-k) ↔ 10-h ≤ k ∧ g < k+3 := by
  simp [dims]
  omega

end Talmud.BalconyGap
