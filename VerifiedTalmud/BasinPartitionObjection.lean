import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 42a:7. Rav Ashi answers the partition objection by specifying pouring in Rabbi Hiyya’s teaching.
MODEL: Distinguish a report applying to direct pouring p from a report leaving open a vessel barrier b. A proof of both directions needs contact and excludes dependence on a partition. Model support for the inference rather than practical instructions.
-/
namespace Talmud.BasinPartitionObjection
open Catalog

def test (v w : Person) (p b d : Prop) := v=«rav-ashi» ∧ w=«rabbi-chiyya» ∧ ((p → ¬b) ∧ (d ↔ ¬b))

theorem criterion (b d : Prop) (q : test «rav-ashi» «rabbi-chiyya» True b d) :
    d ∧ ¬b ∧ ¬test «rav-ashi» «rabbi-chiyya» True (¬b) d := by
  simp [test,«rav-ashi»,«rabbi-chiyya»] at * <;> grind

theorem boundary (p : Prop) :
    test «rav-ashi» «rabbi-chiyya» p True False ∧ test «rav-ashi» «rabbi-chiyya» p False True ↔ ¬p := by
  simp [test,«rav-ashi»,«rabbi-chiyya»] at * <;> grind

end Talmud.BasinPartitionObjection
