import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 68b:9-12. Rabbi Yohanan’s challenge uses a thief’s consecration and Reish Lakish proposes the owners as actors.
MODEL: Take ownership as necessary for effective consecration. Compare possible actors under the hypothesized pre-despair bar on the thief’s title.
-/
namespace Talmud.ConsecrationOwnershipObjection
open Catalog

def test (v : Person) (d t : Prop) := (v=«rabbi-yochanan-b-napacha» ∧ d ∧ t ∨ v=«rabbi-shimon-b-lakish» ∧ ¬t)

theorem criterion (d t : Prop) :
    ¬test «rabbi-yochanan-b-napacha» d t ∧ ¬test «rabbi-shimon-b-lakish» d t ↔ ¬d ∧ t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (d t : Prop) (q : test «rabbi-yochanan-b-napacha» d t) :
    ¬test «rabbi-shimon-b-lakish» d t ∧ test «rabbi-shimon-b-lakish» d (¬t) ∧ ¬test «rabbi-yochanan-b-napacha» False t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.ConsecrationOwnershipObjection
