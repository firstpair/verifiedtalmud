import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 5:1:10. Rabbi Yose reconciles reports attributed to Hizkiyah by reversing designation and kneading.
MODEL: Test allocation to the two explanations by strict event order. Leave simultaneous events and ambiguous personal identities open.
-/
namespace Talmud.KneadingSequenceResolution
open Catalog

def test (k d : Nat) := k<d

theorem criterion (k d : Nat) :
    ¬test k d ∧ ¬test d k ↔ k=d := by
  simp [test] at * <;> grind

theorem boundary (k d x : Nat) (q : test k d) :
    test d (k+x) ↔ d-k<x := by
  simp [test] at * <;> grind

end Talmud.KneadingSequenceResolution
