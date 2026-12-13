import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 7:6:2. Rav Hisda raises the direction of travel for a Torah scroll. Rabbi Yose son of Abun adduces Davidic ancestry and custom.
MODEL: Compare two proposed justifications for reversing the usual direction, personal honor and dynastic precedent.
-/
namespace Talmud.TorahHonorExceptions
open Catalog

def test (v : Person) (h d c : Prop) := v=«rav-chisda» ∧ h ∨ v=«rebbi-yose-b-rebbu-abun» ∧ d ∧ c

theorem criterion (h d c : Prop) :
    test «rebbi-yose-b-rebbu-abun» h d c ∧ ¬test «rav-chisda» h d c ↔ d ∧ c ∧ ¬h := by
  simp [test,«rav-chisda»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

theorem boundary (h d : Prop) :
    (∀ c, test «rav-chisda» h d c ↔ test «rebbi-yose-b-rebbu-abun» h d c) ↔ ¬h ∧ ¬d := by
  constructor
  · intro hq
    have h1 := hq True
    have h2 := hq False
    simp [test,«rav-chisda»,«rebbi-yose-b-rebbu-abun»] at h1 h2
    grind
  · simp [test,«rav-chisda»,«rebbi-yose-b-rebbu-abun»] <;> grind

end Talmud.TorahHonorExceptions
