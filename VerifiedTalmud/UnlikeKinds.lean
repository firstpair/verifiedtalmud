import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 18a:8-9. Rav Pappa explains why the liquid text is read as transmitting impurity to food rather than to another liquid.
MODEL: Restrict to a binary choice of target. Model only exclusion of transmission to the same kind, without asserting it occurs.
-/
namespace Talmud.UnlikeKinds
open Catalog

def test (v : Person) (source target : Prop) := v=«rav-pappa» ∧ ¬(source ↔ target)

theorem target (a b c : Prop) (h : test «rav-pappa» a b) (k : test «rav-pappa» a c) :
    b ↔ c := by
  simp [test] at * <;> grind

theorem chain (a b c : Prop) (h : test «rav-pappa» a b) (k : test «rav-pappa» b c) :
    ¬test «rav-pappa» a c ∧ (a ↔ c) := by
  simp [test] at * <;> grind

end Talmud.UnlikeKinds
