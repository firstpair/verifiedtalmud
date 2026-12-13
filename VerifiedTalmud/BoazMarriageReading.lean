import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:3:3. The exposition links Boaz’s marriage to Ruth with the exclusion of women from the restriction on Moabites and Ammonites.
MODEL: Fix Ruth’s origin and sex. Distinguish removing this restriction from establishing permission in the presence of unrelated obstacles.
-/
namespace Talmud.BoazMarriageReading
open Catalog

def test (v : Person) (wife : Person) (femaleException otherBar admitted : Prop) := v=«boaz» ∧ wife=«ruth» ∧ (admitted ↔ femaleException ∧ ¬otherBar)

theorem criterion (e o : Prop) :
    test «boaz» «ruth» e o True ↔ e ∧ ¬o := by
  simp [test,«boaz»,«ruth»] at * <;> grind

theorem boundary (o a : Prop) :
    test «boaz» «ruth» False o a ∧ test «boaz» «ruth» True o a ↔ o ∧ ¬a := by
  simp [test,«boaz»,«ruth»] at * <;> grind

end Talmud.BoazMarriageReading
