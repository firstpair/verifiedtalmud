import VerifiedTalmud.Catalog

namespace Talmud.AbsalomSons
open Catalog
set_option autoImplicit false

def sons (p : Person) (b q h : Nat) := b=3 ∧ q≤b ∧ h≤b ∧ (p=«rav-yitzhak-b-avudimi» ∧ q=0 ∨ p=«rav-chisda» ∧ h=0)

theorem royal (b q h : Nat) (x : sons «rav-yitzhak-b-avudimi» b q h) (a : 0<h) : q<h ∧ h≤3 ∧ ¬sons «rav-chisda» b q h := by
  have distinct : «rav-yitzhak-b-avudimi» ≠ «rav-chisda» := by decide
  unfold sons at *
  grind

theorem compatible (b q h : Nat) (x : sons «rav-yitzhak-b-avudimi» b q h) (y : sons «rav-chisda» b q h) : 0<b ∧ q+h=0 := by
  have distinct : «rav-yitzhak-b-avudimi» ≠ «rav-chisda» := by decide
  unfold sons at *
  grind

end Talmud.AbsalomSons
