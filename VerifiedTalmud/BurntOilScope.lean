import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 23b:7-8. Rabba cites the risk of adjusting a wick and extends the decree. Rav Ḥisda invokes the Festival ban on burning sacred property.
MODEL: Compare coverage of the explanations in the Sabbath and Festival settings only.
-/
namespace Talmud.BurntOilScope
open Catalog

def test (v : Person) (sabbath festival : Prop) := festival ∨ (v=«rabbah-b-nachmani» ∧ sabbath)

theorem split (s f : Prop) :
    (test «rabbah-b-nachmani» s f ∧ ¬test «rav-chisda» s f) ↔ s ∧ ¬f := by
  simp [test,«rabbah-b-nachmani»,«rav-chisda»] at * <;> grind

theorem extension (s f : Prop) :
    (test «rabbah-b-nachmani» s f ∧ test «rav-chisda» s f) ↔ f := by
  simp [test,«rabbah-b-nachmani»,«rav-chisda»] at * <;> grind

end Talmud.BurntOilScope
