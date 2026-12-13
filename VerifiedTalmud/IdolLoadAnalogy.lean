import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 9:1:1. Akiva transfers the burden impurity rule to an idol by analogy.
MODEL: Represent the transferred mode alongside an independent sufficient ground and compare removing the analogy. No other modes transferred.
-/
namespace Talmud.IdolLoadAnalogy
open Catalog

def test (v : Person) (analogy carried other : Prop) := v=«rabbi-akiva» ∧ (other ∨ analogy ∧ carried)

theorem criterion (c o : Prop) :
    test «rabbi-akiva» True c o ∧ ¬test «rabbi-akiva» False c o ↔ c ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (a o : Prop) :
    (test «rabbi-akiva» a True o ↔ test «rabbi-akiva» a False o) ↔ (a → o) := by
  simp [test] at * <;> grind

end Talmud.IdolLoadAnalogy
