import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 1:2:4. Rabbi Yohanan reports a contest of compliance between Rome and Egypt in the origin story of the festival.
MODEL: Model unique precedence by one side meeting the agreed test while its rival does not. No historical verification or tie rule is assumed.
-/
namespace Talmud.RomanPriorityCompact
open Catalog

def test (v : Person) (r e : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (r ∧ ¬e)

theorem criterion (r e : Prop) :
    (test «rabbi-yochanan-b-napacha» r e ∨ test «rabbi-yochanan-b-napacha» e r) ↔ ¬(r ↔ e) := by
  simp [test] at * <;> grind

theorem boundary (r e : Prop) (q : test «rabbi-yochanan-b-napacha» r e) :
    ¬test «rabbi-yochanan-b-napacha» e r ∧ ¬test «rabbi-yochanan-b-napacha» r (¬e) ∧ test «rabbi-yochanan-b-napacha» (¬e) (¬r) := by
  simp [test] at * <;> grind

end Talmud.RomanPriorityCompact
