import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 57b:7. Apparently conflicting elephant interpretations are assigned to saddled and unsaddled appearances.
MODEL: Model distinct outcomes without assigning the orientation of the contrast, since the original gives no explicit pairing.
-/
namespace Talmud.ElephantDreamSplit
open Catalog

def test (a b : Prop) := ¬(a ↔ b)

theorem criterion (a b : Prop) (q : test a b) :
    (a ↔ ¬b) ∧ test b a := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) (q : test a b) (k : test a c) :
    (b ↔ c) ∧ ¬test b c := by
  simp [test] at * <;> grind

end Talmud.ElephantDreamSplit
