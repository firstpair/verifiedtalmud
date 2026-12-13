import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:5:4. Shmuel’s analogy from sacred vessels supplies an additional objection to Rabbi Zeira’s service.
MODEL: Model the transfer to this instance under priestly status and use of service, separately from the rebuke about mockery. The conclusion is misuse in the sense of the reported argument.
-/
namespace Talmud.PriestlyServiceInference
open Catalog

def test (v w : Person) (p s m : Prop) := v=«shmuel-(amora)» ∧ w=«rav-zera» ∧ (p ∧ s → m)

theorem criterion (p s : Prop) :
    test «shmuel-(amora)» «rav-zera» p s True ∧ ¬test «shmuel-(amora)» «rav-zera» p s False ↔ p ∧ s := by
  simp [test,«shmuel-(amora)»,«rav-zera»] at * <;> grind

theorem boundary (p s m : Prop) (q : test «shmuel-(amora)» «rav-zera» p s m) (h : p) (k : ¬m) :
    ¬s ∧ test «shmuel-(amora)» «rav-zera» p False m := by
  simp [test,«shmuel-(amora)»,«rav-zera»] at * <;> grind

end Talmud.PriestlyServiceInference
