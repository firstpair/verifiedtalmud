import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 5:2:6. Rabbi Abbahu reports an inference from hands to second-degree food, followed by a challenge about doubtful transmission.
MODEL: Test whether extending the inference to doubt is independent of the first comparison. Use the objection’s differing results under doubt, without resolving its later qualification.
-/
namespace Talmud.FluidInferenceAndDoubt
open Catalog

def test (v : Person) (h s a b : Prop) := v=«rabbi-abahu» ∧ ((h → s) ∧ a ∧ ¬b)

theorem criterion (h s a b : Prop) (q : test «rabbi-abahu» h s a b) (k : h) :
    s ∧ ¬(a → b) := by
  simp [test] at * <;> grind

theorem boundary (s a b : Prop) :
    test «rabbi-abahu» True s a b ∧ test «rabbi-abahu» False s a b ↔ s ∧ a ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.FluidInferenceAndDoubt
