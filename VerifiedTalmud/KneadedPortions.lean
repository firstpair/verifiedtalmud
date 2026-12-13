import VerifiedTalmud.Catalog

namespace Talmud.KneadedPortions
open Catalog
set_option autoImplicit false

/- A type contains ten equal dough units, one due as the gift. -/
def compressed (p : Person) (kinds loaves : Nat) :=
  p = «rav-tovi-b-rav-ketina» ∧ kinds = 4 ∧ loaves = kinds

theorem impossible_after (k n : Nat) (h : compressed «rav-tovi-b-rav-ketina» k n) :
    ¬∃ whole : Nat, whole ≤ n ∧ 10*whole = k := by
  unfold compressed at h
  rintro ⟨w,_,hw⟩
  omega

theorem reserve_first (k n : Nat) (h : compressed «rav-tovi-b-rav-ketina» k n) :
    ∃ left : Nat, k + n*left = 40 ∧ ∀ m, k + n*m = 40 → m = left := by
  obtain ⟨_,rfl,rfl⟩ := h
  exact ⟨9,by decide,fun m hm => by omega⟩

end Talmud.KneadedPortions
