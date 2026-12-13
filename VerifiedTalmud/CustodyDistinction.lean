import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 95a:6. Rav bars meat lost from view. The Gemara distinguishes Rabbi’s case of meat found in another’s possession.
MODEL: Keep the market and source conditions fixed. Compare the broad loss-of-sight reading with the custody exception.
-/
namespace Talmud.CustodyDistinction
open Catalog

def test (v : Person) (unseen held : Prop) := ¬unseen ∨ (v=«rabi» ∧ held)

theorem gap (u h : Prop) :
    (test «rabi» u h ∧ ¬test «rav» u h) ↔ u ∧ h := by
  simp [test,«rav»,«rabi»] at * <;> grind

theorem unknown (u : Prop) :
    (test «rabi» u True ∧ test «rabi» u False) ↔ test «rav» u False := by
  simp [test,«rav»,«rabi»] at * <;> grind

end Talmud.CustodyDistinction
