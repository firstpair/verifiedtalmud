import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 5:1:13. Rabbi Yose bar Hanina distinguishes contact from carrying and the reply contests transfer to teruma based on possible conversion.
MODEL: Test an inference from the meat comparison requiring both a residual effect and inability of the surrounding material to acquire the other status. No claim about other laws of mixtures.
-/
namespace Talmud.TerumaMixtureAnalogy
open Catalog

def test (v : Person) (r c : Prop) := v=«rabbi-yose-b-chanina» ∧ (r ∧ ¬c)

theorem criterion (r c : Prop) :
    test «rabbi-yose-b-chanina» r False ∧ ¬test «rabbi-yose-b-chanina» r c ↔ r ∧ c := by
  simp [test] at * <;> grind

theorem boundary (r c : Prop) :
    (test «rabbi-yose-b-chanina» r c ↔ test «rabbi-yose-b-chanina» (¬r) c) ↔ c := by
  simp [test] at * <;> grind

end Talmud.TerumaMixtureAnalogy
