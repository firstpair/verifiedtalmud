import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 91b:16-17. The blessing extends to produce not normally aged. Pappa names dates, beer and a fish dish as exceptions.
MODEL: Distinguish the general blessing from Pappa’s practical preference claim. An exception withholds preference without asserting deterioration.
-/
namespace Talmud.AgingExceptions
open Catalog

def test (v : Person) (general older excluded : Prop) := v=«rav-pappa» ∧ older ∧ (general ∨ ¬excluded)

theorem criterion (o e : Prop) :
    test «rav-pappa» True o e ∧ ¬test «rav-pappa» False o e ↔ o ∧ e := by
  simp [test] at * <;> grind

theorem boundary (o : Prop) :
    (∀ e : Prop, test «rav-pappa» True o e ↔ test «rav-pappa» False o e) ↔ ¬o := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h e
    simp [test,h]

end Talmud.AgingExceptions
