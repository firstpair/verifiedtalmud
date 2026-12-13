import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 11a:4-6. Tarfon lists dispositions and Rava selects the intermediate three dinars. The reconciliation distinguishes consultation from independent action.
MODEL: Use the English gloss of two and four dinars at the extremes. Compare the recommended floor with positive independent value in whole dinars.
-/
namespace Talmud.DonkeyRedemptionAdvice
open Catalog

def test (v : Person) (consult : Prop) (amount : Nat) := v=«rabbi-tarfon» ∧ (amount=2 ∨ amount=3 ∨ amount=4) ∨ v=«rava» ∧ (consult ∧ 3≤amount ∨ ¬consult ∧ 0<amount)

theorem criterion (a : Nat) :
    test «rabbi-tarfon» True a ∧ test «rava» False a ∧ ¬test «rava» True a ↔ a=2 := by
  simp [test,«rabbi-tarfon»,«rava»] at * <;> grind

theorem boundary (a : Nat) :
    test «rabbi-tarfon» True a ∧ test «rava» True a ∧ 2*a=2+4 ↔ a=3 := by
  simp [test,«rabbi-tarfon»,«rava»] at * <;> grind

end Talmud.DonkeyRedemptionAdvice
