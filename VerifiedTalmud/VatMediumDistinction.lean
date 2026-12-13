import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 3:2:6. Rabbi Yohanan’s immediate treatment of the trampled vat is contrasted with the workers’ rule by distinguishing wine from oil.
MODEL: Test the objection under a shared yes-or-no readiness predicate. The first observation fixes a positive answer. For the workers take small size or stirring as the exceptions. Equal media require equal answers. This is a consistency test, not an identification of impurity with heave.
-/
namespace Talmud.VatMediumDistinction
open Catalog

def test (v : Person) (m s t p : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((p ↔ s ∨ t) ∧ (m → p))

theorem criterion (m s t p : Prop) (h : test «rabbi-yochanan-b-napacha» m s t p) (k : ¬s) (l : ¬t) :
    ¬m ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (s t p : Prop) (h : test «rabbi-yochanan-b-napacha» False s t p) :
    test «rabbi-yochanan-b-napacha» True s t p ↔ s ∨ t := by
  simp [test] at * <;> grind

end Talmud.VatMediumDistinction
