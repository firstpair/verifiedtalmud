import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 47a:11. Rav and Levi disagree over whose vessel effects exchange.
MODEL: Use two exclusive parties. Track whether the acquirer supplied and whether the acquirer received the vessel, holding other requisites fixed.
-/
namespace Talmud.ExchangeVesselDirection
open Catalog

def test (v : Person) (s r : Prop) := v=«rav» ∧ s ∧ ¬r ∨ v=«levi-b-sisi» ∧ ¬s ∧ r

theorem criterion (s r : Prop) :
    ¬test «rav» s r ∧ ¬test «levi-b-sisi» s r ↔ (s ↔ r) := by
  simp [test,«rav»,«levi-b-sisi»] at * <;> grind

theorem boundary (s r : Prop) (q : test «rav» s r) :
    test «levi-b-sisi» r s ∧ ¬test «levi-b-sisi» (¬s) r ∧ ¬test «levi-b-sisi» s (¬r) := by
  simp [test,«rav»,«levi-b-sisi»] at * <;> grind

end Talmud.ExchangeVesselDirection
