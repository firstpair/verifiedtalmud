import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 49a:5-8. Mar bar Rav Ashi objects to inferring agreement from an omitted dispute by adducing a monetary parallel.
MODEL: Model only the argument from silence. A prior statement may carry over, without resolving Ulla’s independent baraita.
-/
namespace Talmud.SilentDisagreement
open Catalog

def test (v : Person) (explicit prior : Prop) := explicit ∨ (v=«mar-b-rav-ashi» ∧ prior)

theorem failure (e p : Prop) :
    (test «mar-b-rav-ashi» e p ∧ ¬test «rav-ashi» e p) ↔ ¬e ∧ p := by
  simp [test,«rav-ashi»,«mar-b-rav-ashi»] at * <;> grind

theorem insufficient :
    ¬∃ f : Prop → Prop, ∀ p : Prop, test «mar-b-rav-ashi» False p ↔ f False := by
  rintro ⟨f,h⟩; have x:=h True; have y:=h False; simp [test,«mar-b-rav-ashi»] at x y; exact y x

end Talmud.SilentDisagreement
