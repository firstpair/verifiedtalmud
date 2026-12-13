import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 5:2:7. Rabbi Akiva’s rule for imported produce challenges extending the proposed disagreement to hallah.
MODEL: Test whether an exemption for the produce is compatible with applying the import rule. Let i mean brought into the Land, h liability and t application of that rule. The hypothetical alternative remains open.
-/
namespace Talmud.ImportedProduceQuestion
open Catalog

def test (v : Person) (i t h : Prop) := v=«rabbi-akiva» ∧ ((i ∧ t → h))

theorem criterion (i t : Prop) :
    test «rabbi-akiva» i t True ∧ ¬test «rabbi-akiva» i t False ↔ i ∧ t := by
  simp [test] at * <;> grind

theorem boundary (i h : Prop) :
    test «rabbi-akiva» i False h ∧ ¬test «rabbi-akiva» i True h ↔ i ∧ ¬h := by
  simp [test] at * <;> grind

end Talmud.ImportedProduceQuestion
