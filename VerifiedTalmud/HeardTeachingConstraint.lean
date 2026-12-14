import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 66b:9-11. Rabbi Eliezer’s evasive responses are explained by his practice of reporting only what he learned from his teacher.
MODEL: Treat prior hearing as necessary for a substantive answer. Leave reasons for silence otherwise unconstrained.
-/
namespace Talmud.HeardTeachingConstraint
open Catalog

def test (v : Person) (h a : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((a → h))

theorem criterion (h : Prop) :
    test «rabbi-eliezer-b-hyrcanus» h False ∧ test «rabbi-eliezer-b-hyrcanus» (¬h) False ∧ ¬test «rabbi-eliezer-b-hyrcanus» False True := by
  simp [test] at * <;> grind

theorem boundary (h a : Prop) (q : test «rabbi-eliezer-b-hyrcanus» h a) :
    ¬test «rabbi-eliezer-b-hyrcanus» (¬h) a ↔ a := by
  simp [test] at * <;> grind

end Talmud.HeardTeachingConstraint
