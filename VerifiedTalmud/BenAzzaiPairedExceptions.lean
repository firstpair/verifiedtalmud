import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 62b:1. Ben Azzai gives distinct exceptions for lying and sitting.
MODEL: Test combinations of the ground and beam exceptions in the maxim alone.
-/
namespace Talmud.BenAzzaiPairedExceptions
open Catalog

def test (v : Person) (g b : Prop) := v=«shimon-b-azzai» ∧ (¬g ∧ ¬b)

theorem criterion (g b : Prop) :
    ¬test «shimon-b-azzai» g b ∧ test «shimon-b-azzai» False b ↔ g ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (g b : Prop) :
    ¬test «shimon-b-azzai» g b ∧ ¬test «shimon-b-azzai» False b ∧ ¬test «shimon-b-azzai» g False ↔ g ∧ b := by
  simp [test] at * <;> grind

end Talmud.BenAzzaiPairedExceptions
