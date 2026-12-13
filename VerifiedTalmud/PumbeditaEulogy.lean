import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 153a:3. Rabbah answers Abaye that two responsive listeners would suffice despite the town’s hostility.
MODEL: Contrast the sufficiency of the two named listeners with demanding a town-wide response. Do not infer that two are necessary or decide any afterlife claim.
-/
namespace Talmud.PumbeditaEulogy
open Catalog

def test (v w : Person) (a b t : Prop) := v=«abaye» ∧ w=«rabbah-b-nachmani» ∧ ((a ∧ b → t))

theorem criterion (a b : Prop) :
    ¬test «abaye» «rabbah-b-nachmani» a b False ↔ a ∧ b := by
  simp [test,«abaye»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (a t : Prop) :
    test «abaye» «rabbah-b-nachmani» a False t ∧ ¬test «abaye» «rabbah-b-nachmani» a True t ↔ a ∧ ¬t := by
  simp [test,«abaye»,«rabbah-b-nachmani»] at * <;> grind

end Talmud.PumbeditaEulogy
