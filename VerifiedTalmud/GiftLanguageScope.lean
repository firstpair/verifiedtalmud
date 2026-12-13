import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 129a:12. Rav Naḥman and Rav Sheshet dispute how far gift language reaches in a mixed inheritance declaration.
MODEL: Each flag means two rather than one. Treat the report as a proposed rule.
-/
namespace Talmud.GiftLanguageScope
open Catalog

def test (v : Person) (twoPeople twoFields : Prop) := v=«rav-sheshet» ∨ ¬twoPeople ∨ ¬twoFields

theorem boundary (p f : Prop) :
    (test «rav-sheshet» p f ∧ ¬test «rav-nachman-b-yaakov» p f) ↔ p ∧ f := by
  simp [test,«rav-nachman-b-yaakov»,«rav-sheshet»] at * <;> grind

theorem subcases (p f : Prop) :
    (test «rav-nachman-b-yaakov» p False ∧ test «rav-nachman-b-yaakov» False f ∧ ¬test «rav-nachman-b-yaakov» p f) ↔ p ∧ f := by
  simp [test,«rav-nachman-b-yaakov»,«rav-sheshet»] at * <;> grind

end Talmud.GiftLanguageScope
