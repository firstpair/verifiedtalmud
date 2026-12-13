import VerifiedTalmud.Catalog

namespace Talmud.SilverAppearance
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 4:4:8.
MODELING: Test the literal single-layer account against the suggested comparative appearance reading. Assume exclusive materials at the same surface. -/

def singleLayer (gold : Prop) (silver : Prop) := ¬(gold ∧ silver)

def literal (gold : Prop) (silver : Prop) := gold ∧ silver

def comparison (gold : Prop) (looksSilver : Prop) := gold ∧ looksSilver

theorem materialConflict (gold : Prop) (silver : Prop) : singleLayer gold silver → ¬literal gold silver := by
  unfold singleLayer literal at *
  grind

theorem apparentSilver (gold : Prop) (silver : Prop) (looksSilver : Prop) : gold → (singleLayer gold silver ∧ comparison gold looksSilver ↔ looksSilver ∧ ¬silver) := by
  unfold singleLayer comparison at *
  grind

end Talmud.SilverAppearance
