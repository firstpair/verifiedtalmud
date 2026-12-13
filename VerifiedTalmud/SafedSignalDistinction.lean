import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 2:1:8. Rabbi Abbahu distinguishes Safed’s communication of knowledge from the beacon system discontinued by Rabbi.
MODEL: Under the discontinuation take an observed light l to be accounted for by a local acknowledgment a or a formal relay r. In this binary explanation only the former remains possible. Visibility alone need not engender a relay.
-/
namespace Talmud.SafedSignalDistinction
open Catalog

def test (v w : Person) (l a r : Prop) := v=«rabbi-abahu» ∧ w=«rabi» ∧ ((l ↔ a ∨ r) ∧ ¬r)

theorem criterion (a r : Prop) :
    test «rabbi-abahu» «rabi» True a r ↔ a ∧ ¬r := by
  simp [test,«rabbi-abahu»,«rabi»] at * <;> grind

theorem boundary (l a : Prop) :
    test «rabbi-abahu» «rabi» l a False ∧ ¬test «rabbi-abahu» «rabi» l (¬a) False ↔ (l ↔ a) := by
  simp [test,«rabbi-abahu»,«rabi»] at * <;> grind

end Talmud.SafedSignalDistinction
