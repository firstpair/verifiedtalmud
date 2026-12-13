import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 11b:6. Rav Yehuda transmits Rav Asi's distinction. The example in 11b:8 specifies four zuzim against half a zuz.
MODEL: Compare whole sela counts using half-zuz units. The Torah side is limited to specified amounts.
-/
namespace Talmud.SelaDenominations
open Catalog

def equalValue (report : Person) (tyrian provincial : Nat) :=
  report = «rav-yehudah-b-yechezkel» ∧ 8 * tyrian = provincial

theorem exchange (p : Nat) : (∃ t, equalValue «rav-yehudah-b-yechezkel» t p) ↔ p % 8 = 0 := by
  simp only [equalValue, eq_self, true_and]
  constructor
  · rintro ⟨t,h⟩
    omega
  · exact fun h => ⟨p / 8, by omega⟩

theorem error (n t : Nat) (h : equalValue «rav-yehudah-b-yechezkel» n t) :
    t - n = 7 * n := by
  unfold equalValue at h
  omega

end Talmud.SelaDenominations
