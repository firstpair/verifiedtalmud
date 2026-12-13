import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 3:7:4. Rabbi Eliezer reads all dwellings broadly whereas the Rabbis account for exported grain.
MODEL: Consider grain in the Land and abroad, with l local destination, o local origin and e selecting Rabbi Eliezer. Compare only their two readings of the geographic clause.
-/
namespace Talmud.NewGrainExportScope
open Catalog

def test (v : Person) (e l o : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (e ∨ l ∨ o)

theorem criterion (l o : Prop) :
    test «rabbi-eliezer-b-hyrcanus» True l o ∧ ¬test «rabbi-eliezer-b-hyrcanus» False l o ↔ ¬l ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (e o : Prop) :
    test «rabbi-eliezer-b-hyrcanus» e True o ∧ ¬test «rabbi-eliezer-b-hyrcanus» e False o ↔ ¬e ∧ ¬o := by
  simp [test] at * <;> grind

end Talmud.NewGrainExportScope
