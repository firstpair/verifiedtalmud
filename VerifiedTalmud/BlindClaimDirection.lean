import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 86a:13. The Gemara proposes that Rabbi Yehuda’s exemption applies to paying for embarrassment rather than receiving compensation.
MODEL: Compare a debtor-only and a symmetric exclusion as hypothetical readings. Let d and c indicate debtor and claimant blindness, and e an independently established basis for payment.
-/
namespace Talmud.BlindClaimDirection
open Catalog

def test (v : Person) (s d c e : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (e ∧ ¬d ∧ (s → ¬c))

theorem criterion (d c e : Prop) :
    test «rabbi-yehudah-b-ilai» False d c e ∧ ¬test «rabbi-yehudah-b-ilai» True d c e ↔ c ∧ ¬d ∧ e := by
  simp [test] at * <;> grind

theorem boundary (d c e : Prop) :
    test «rabbi-yehudah-b-ilai» False d c e ∧ test «rabbi-yehudah-b-ilai» False c d e ↔ test «rabbi-yehudah-b-ilai» True d c e := by
  simp [test] at * <;> grind

end Talmud.BlindClaimDirection
