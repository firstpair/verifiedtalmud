import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 59a:10-12. Rav Hisda’s mouth test where hooves cannot be inspected requires distinguishing a young camel.
MODEL: Test the inference using absence of upper teeth, rumination and young camel status. In the class under discussion take a missing upper row to imply rumination and require any nonkosher ruminating exception with this dental sign to be a young camel.
-/
namespace Talmud.HooflessMouthException
open Catalog

def test (v : Person) (a r c k : Prop) := v=«rav-chisda» ∧ ((a → r) ∧ (a ∧ r ∧ ¬k → c))

theorem criterion (a r c k : Prop) (h : test «rav-chisda» a r c k) (q : a) (e : ¬c) :
    r ∧ k := by
  simp [test] at * <;> grind

theorem boundary (a c : Prop) :
    (∃ r : Prop, test «rav-chisda» a r c False) ↔ ¬a ∨ c := by
  constructor
  · rintro ⟨r,h⟩
    simp [test] at h
    grind
  · intro h
    exact ⟨True, by simp [test] <;> grind⟩

end Talmud.HooflessMouthException
