import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 2b:12-14. Rabbi Yoḥanan’s account refutes a denial of an offer. The objection then shifts to nonacceptance and compulsion.
MODEL: Separate an offer from acceptance and from coercion. Test the consistency of the revised plea without validating it.
-/
namespace Talmud.OfferAndAcceptance
open Catalog

def test (v : Person) (offered accepted compelled : Prop) := v=«rabbi-yochanan-b-napacha» ∧ offered ∧ ¬accepted ∧ (compelled → offered)

theorem criterion (o a c : Prop) :
    test «rabbi-yochanan-b-napacha» o a c ∧ ¬(c ∧ ¬a) ↔ o ∧ ¬a ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (o a c : Prop) (h : test «rabbi-yochanan-b-napacha» o a c) :
    (o → a) ↔ (c ∧ ¬c) := by
  simp [test] at * <;> grind

end Talmud.OfferAndAcceptance
