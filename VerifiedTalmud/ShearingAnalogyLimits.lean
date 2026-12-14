import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 136a:20-22. The analogy to teruma is tested against the two verse exclusions and the separate first-only reading.
MODEL: Represent the proposed transfer by three features, an additional fifth, a heavenly consequence and subsequent tithes. Each limitation blocks its own feature, without supplying the names expanded by the translation.
-/
namespace Talmud.ShearingAnalogyLimits
open Catalog

def test (a b c f h t : Prop) := (a → ¬f) ∧ (b → ¬h) ∧ (c → ¬t)

theorem criterion (a b c : Prop) :
    test a b c True False False ∧ ¬test a b c False True False ↔ ¬a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a b c f h t : Prop) (q : test a b c f h t) :
    test a b c (¬f) (¬h) (¬t) ↔ ¬a ∧ ¬b ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.ShearingAnalogyLimits
