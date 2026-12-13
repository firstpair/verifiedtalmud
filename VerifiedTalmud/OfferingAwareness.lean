import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 26b:1-5. Rav Naḥman uses ignorance about the offering while knowing the oath prohibition. Its exceptional status can reconcile the Rabbis.
MODEL: Compare the exceptional case with the ordinary objection for this specific kind of ignorance alone.
-/
namespace Talmud.OfferingAwareness
open Catalog

def test (v : Person) (special knowsBan knowsOffering : Prop) := v=«rav-nachman-b-yaakov» ∧ special ∧ knowsBan ∧ ¬knowsOffering

theorem boundary (b o : Prop) :
    (test «rav-nachman-b-yaakov» True b o ∧ ¬test «rav-nachman-b-yaakov» False b o) ↔ b ∧ ¬o := by
  simp [test] at * <;> grind

theorem separate (s b o : Prop) (h : test «rav-nachman-b-yaakov» s b o) :
    ¬test «rav-nachman-b-yaakov» s o b ∧ ¬test «rav-nachman-b-yaakov» s b b := by
  simp [test] at * <;> grind

end Talmud.OfferingAwareness
