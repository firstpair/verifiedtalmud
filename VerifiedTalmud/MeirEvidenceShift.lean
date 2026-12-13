import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 75a:15. Rabbi Meir puts the evidentiary burden on opposite sides before and after entry into the husband’s domain.
MODEL: Track whether the claim of prior onset prevails under each default. Require consistent evidence of prior or later onset and take absence of proof against the party bearing the burden.
-/
namespace Talmud.MeirEvidenceShift
open Catalog

def test (v : Person) (h p l : Prop) := v=«rabbi-meir» ∧ (¬(p ∧ l) ∧ (p ∨ ¬h ∧ ¬l))

theorem criterion (p l : Prop) :
    test «rabbi-meir» False p l ∧ ¬test «rabbi-meir» True p l ↔ ¬p ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (p l : Prop) (k : ¬(p ∧ l)) :
    ((test «rabbi-meir» False p l ↔ test «rabbi-meir» True p l) ↔ p ∨ l) := by
  simp [test] at * <;> grind

end Talmud.MeirEvidenceShift
