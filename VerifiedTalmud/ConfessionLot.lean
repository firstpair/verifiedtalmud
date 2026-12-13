import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 40a:3-5. The Gemara suggests Rabbi Shimon disputes one requirement or two depending on what the Rabbis meant by drawing lots.
MODEL: Track indispensability of drawing and confession, not placement. The placement reading assumes indispensable drawing.
-/
namespace Talmud.ConfessionLot
open Catalog

def test (v : Person) (drawing confession : Prop) := v=«shimon-bar-yochai» ∧ ¬drawing ∧ confession

theorem one (d : Prop) :
    (test «shimon-bar-yochai» d True ∧ ¬test «shimon-bar-yochai» d False) ↔ ¬d := by
  simp [test] at * <;> grind

theorem both (d c : Prop) :
    (¬test «shimon-bar-yochai» (¬d) c ∧ ¬test «shimon-bar-yochai» d (¬c) ∧ ¬test «shimon-bar-yochai» d c) ↔ d ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.ConfessionLot
