import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 10a:5-6. Rava and Rabbi Hiyya accept multiple examples of one principle, with the discussion explaining why figs and meat each matter.
MODEL: Limit possible explanations to the broad reading, grape confusion alone or wine pairing alone. Flags mark evidence from figs and meat and the two narrow readings respectively. Each narrow reading excludes the other example.
-/
namespace Talmud.RepeatedNazirExamples
open Catalog

def test (v w : Person) (f m x y : Prop) := v=«rava» ∧ w=«rabbi-chiyya» ∧ (¬(x ∧ y) ∧ (f → ¬y) ∧ (m → ¬x))

theorem criterion (f m : Prop) :
    (¬test «rava» «rabbi-chiyya» f m True False ∧ ¬test «rava» «rabbi-chiyya» f m False True) ↔ f ∧ m := by
  simp [test,«rava»,«rabbi-chiyya»] at * <;> grind

theorem boundary (f m x y : Prop) (h : test «rava» «rabbi-chiyya» f m x y) (q : x ∨ y) :
    ¬test «rava» «rabbi-chiyya» (¬f) (¬m) x y ∧ ¬(f ∧ m) := by
  simp [test,«rava»,«rabbi-chiyya»] at * <;> grind

end Talmud.RepeatedNazirExamples
