import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 3:9:1-2. Rabbi Yose ben Nehorai’s educational principle prompts the explanation that the adult responds.
MODEL: Distinguish a teaching role from discharging another’s duty unassisted. Leave the form of response open, since the Hebrew mentions Amen and then cites repetition.
-/
namespace Talmud.MinorInstruction
open Catalog

def test (v : Person) (training response delegate : Prop) := v=«rebbi-yose-b-rebbi-nahorai» ∧ (training → ¬delegate) ∧ (delegate ∨ response)

theorem forced (r d : Prop) :
    test «rebbi-yose-b-rebbi-nahorai» True r d ↔ r ∧ ¬d := by
  simp [test] at * <;> grind

theorem ambiguity (t r : Prop) :
    test «rebbi-yose-b-rebbi-nahorai» t r True ∧ test «rebbi-yose-b-rebbi-nahorai» t r False ↔ ¬t ∧ r := by
  simp [test] at * <;> grind

end Talmud.MinorInstruction
