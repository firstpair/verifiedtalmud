import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 49a:5-6. Rav and Yoḥanan differ on withdrawing a verbal commitment. Abaye limits the objection to insincerity at the outset.
MODEL: Compare exposure to either the initial sincerity objection or a subsequent bad-faith objection. Exclude transactions already acquired.
-/
namespace Talmud.VerbalCommitmentAndIntent
open Catalog

def test (v : Person) (insincere withdrawn : Prop) := (v=«rav» ∨ v=«rabbi-yochanan-b-napacha») ∧ (insincere ∨ v=«rabbi-yochanan-b-napacha» ∧ withdrawn)

theorem criterion (i w : Prop) :
    test «rabbi-yochanan-b-napacha» i w ∧ ¬test «rav» i w ↔ w ∧ ¬i := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (w : Prop) :
    test «rabbi-yochanan-b-napacha» True w ∧ ¬test «rabbi-yochanan-b-napacha» False w ↔ ¬w := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.VerbalCommitmentAndIntent
