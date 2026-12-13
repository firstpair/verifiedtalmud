import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 6:2:7. Rabbi Yose son of Rabbi Abun objects to treating desecration as a matter of appearances.
MODEL: Compare an appearance-only objection with one allowing a substantive independent ground, without settling the reported silence.
-/
namespace Talmud.AppearanceOrDesecration
open Catalog

def test (v : Person) (a s d : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ (a ∨ (s ∧ d))

theorem criterion (a d : Prop) :
    test «rebbi-yose-b-rebbu-abun» a True d ∧ ¬test «rebbi-yose-b-rebbu-abun» a False d ↔ d ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (a s : Prop) :
    (test «rebbi-yose-b-rebbu-abun» a s True ↔ test «rebbi-yose-b-rebbu-abun» a s False) ↔ a ∨ ¬s := by
  simp [test] at * <;> grind

end Talmud.AppearanceOrDesecration
