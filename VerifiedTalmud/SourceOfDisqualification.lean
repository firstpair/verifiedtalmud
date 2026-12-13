import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:2:3. Rabbi Yose ben Abun explains the wider opinion through the same analogy used for the narrower opinion.
MODEL: Compare scope only for the stated condition. The second reading adds natural origin rather than removing human origin.
-/
namespace Talmud.SourceOfDisqualification
open Catalog

def test (v : Person) (h a : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ (h ∨ a)

theorem criterion (h a : Prop) :
    test «rebbi-yose-b-rebbu-abun» h a ∧ ¬h ↔ a ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (h a : Prop) :
    test «rebbi-yose-b-rebbu-abun» h a ∧ test «rebbi-yose-b-rebbu-abun» h (¬a) ↔ h := by
  simp [test] at * <;> grind

end Talmud.SourceOfDisqualification
