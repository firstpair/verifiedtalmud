import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 2:10:7. Rabbi Yose ben Abun adds a family parallel to the field ceremony of separation and return.
MODEL: Let f distinguish the family case from the land case and r mark restoration. The same visible distribution is witnessed in every case. Test a child’s recollection of the announced domain d and direction t only when those words were heard h.
-/
namespace Talmud.ClippingCeremonyEvidence
open Catalog

def test (v : Person) (f r h d t : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ (h → ((f ↔ d) ∧ (r ↔ t)))

theorem criterion (f r h d t : Prop) :
    test «rebbi-yose-b-rebbu-abun» f r h d t ∧ test «rebbi-yose-b-rebbu-abun» f (¬r) h d t ↔ ¬h := by
  simp [test] at * <;> grind

theorem boundary (f r g q d t : Prop) (a : test «rebbi-yose-b-rebbu-abun» f r True d t) (b : test «rebbi-yose-b-rebbu-abun» g q True d t) :
    (f ↔ g) ∧ (r ↔ q) := by
  simp [test] at * <;> grind

end Talmud.ClippingCeremonyEvidence
