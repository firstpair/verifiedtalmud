import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 30b:14. Rav Nahman bar Yitzhak (30b:13) explains the two valuations.
MODEL: integer rates per remaining year, ties use either rate.
-/
namespace Talmud.RedemptionRates
open Catalog

def basis (v : Person) (sale now rate : Nat) :=
  v = «rav-nahman-b-yitzhak» ∧
  ((sale ≤ now ∧ rate = sale) ∨ (now ≤ sale ∧ rate = now))

theorem greatestBound (s n r : Nat) :
    basis «rav-nahman-b-yitzhak» s n r ↔
      r ≤ s ∧ r ≤ n ∧ ∀ x, x ≤ s → x ≤ n → x ≤ r := by
  simp [basis]
  constructor
  · grind
  · rintro ⟨_,_,h⟩
    have := h (min s n)
    omega

theorem increase (s n m r t : Nat) (h : n < m)
    (a : basis «rav-nahman-b-yitzhak» s n r)
    (b : basis «rav-nahman-b-yitzhak» s m t) :
    t-r ≤ m-n ∧ (r < t ↔ n < s) ∧ (t-r = m-n ↔ m ≤ s) := by
  unfold basis at *
  omega

end Talmud.RedemptionRates
