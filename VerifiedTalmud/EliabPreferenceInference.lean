import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 66b:9. Eliab’s rejection is read as withdrawal of prior favor rather than simple nonselection.
MODEL: Separate earlier favor and present choice. Treat the marked verb as sufficient for the stronger reading and ordinary nonselection as silent about earlier favor.
-/
namespace Talmud.EliabPreferenceInference
open Catalog

def test (v : Person) (r f c : Prop) := v=«eliab» ∧ ((¬c ∧ (r → f)))

theorem criterion (r f : Prop) :
    test «eliab» r f False ∧ ¬test «eliab» r (¬f) False ↔ r ∧ f := by
  simp [test] at * <;> grind

theorem boundary (f c : Prop) :
    test «eliab» False f c ∧ ¬test «eliab» True f c ↔ ¬f ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.EliabPreferenceInference
