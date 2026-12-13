import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 120b:9-11. Yose’s indirect-action cases are reconciled by distinguishing direct prohibition from the extra concern about agitation over property.
MODEL: Track the two levels of restriction without generalizing the concern beyond the case presented.
-/
namespace Talmud.IndirectActionQualification
open Catalog

def test (v : Person) (extra direct agitated : Prop) := v=«rabbi-yose-b-chalafta» ∧ (direct ∨ extra ∧ agitated)

theorem criterion (d a : Prop) :
    test «rabbi-yose-b-chalafta» True d a ∧ ¬test «rabbi-yose-b-chalafta» False d a ↔ ¬d ∧ a := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) :
    (∀ a : Prop, test «rabbi-yose-b-chalafta» True d a ↔ test «rabbi-yose-b-chalafta» False d a) ↔ d := by
  constructor
  · intro h
    simpa [test] using (h True).mp (by simp [test])
  · intro h a
    simp [test,h]

end Talmud.IndirectActionQualification
