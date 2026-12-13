import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 50a:5-6. Rabbi Yishmael infers public liability while Rabbi Akiva identifies a separate need for the digging clause.
MODEL: Compare coverage sufficing for either act with the hypothetical stricter reading for a newly dug pit. This is a rejected alternative in Akiva’s reasoning.
-/
namespace Talmud.CoveringAndFilling
open Catalog

def test (v : Person) (d c f : Prop) := c ∧ (v=«rabbi-yishmael-b-elisha» ∨ v=«rabbi-akiva» ∧ (d → f))

theorem criterion (d c f : Prop) :
    test «rabbi-yishmael-b-elisha» d c f ∧ ¬test «rabbi-akiva» d c f ↔ c ∧ d ∧ ¬f := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (c f : Prop) :
    (test «rabbi-akiva» True c f ↔ test «rabbi-akiva» False c f) ↔ (c → f) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.CoveringAndFilling
