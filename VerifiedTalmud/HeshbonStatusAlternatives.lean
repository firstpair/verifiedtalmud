import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 6:1:20. Rabbi Yose son of Rabbi Bun reduces the Ammon and Moab question to an intervening change of status.
MODEL: Use two exclusive legal outcomes. The first flag records the debated change through Sihon and Og, without deciding it. Compare two reconstructions of the same purchase.
-/
namespace Talmud.HeshbonStatusAlternatives
open Catalog

def test (v : Person) (c o : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ (((c → o) ∧ (¬c → ¬o)))

theorem criterion (c o a b : Prop) (h : test «rebbi-yose-b-rebbu-abun» c o) (q : test «rebbi-yose-b-rebbu-abun» a b) :
    (¬(o ↔ b)) ↔ ¬(c ↔ a) := by
  simp [test] at * <;> grind

theorem boundary (c o : Prop) (h : test «rebbi-yose-b-rebbu-abun» c o) :
    ¬test «rebbi-yose-b-rebbu-abun» (¬c) o ∧ test «rebbi-yose-b-rebbu-abun» (¬c) (¬o) := by
  simp [test] at * <;> grind

end Talmud.HeshbonStatusAlternatives
