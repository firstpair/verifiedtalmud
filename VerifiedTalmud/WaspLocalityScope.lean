import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 14:1:3. Rabbi Yannai’s wasp statement is followed by a list specifying Nineveh and a later danger qualification.
MODEL: Test a possible local restriction against the general wasp wording, keeping the later danger condition as a hypothetical additional requirement. No practical rule follows.
-/
namespace Talmud.WaspLocalityScope
open Catalog

def test (v : Person) (l n d h : Prop) := v=«rabbi-yannai» ∧ ((l → n) ∧ (d → h))

theorem criterion (n d h : Prop) :
    test «rabbi-yannai» False n d h ∧ ¬test «rabbi-yannai» True n d h ↔ ¬n ∧ (¬d ∨ h) := by
  simp [test] at * <;> grind

theorem boundary (n h : Prop) :
    (test «rabbi-yannai» True n False h ↔ test «rabbi-yannai» False n True h) ↔ (n ↔ h) := by
  simp [test] at * <;> grind

end Talmud.WaspLocalityScope
