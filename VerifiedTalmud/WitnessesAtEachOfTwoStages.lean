import VerifiedTalmud.Catalog
/-! 88a:8. Count witness attestations separately for warning and administration under Rabbi Yehoshua. Attestations at different stages can come from the same witnesses. -/
namespace Talmud.WitnessesAtEachOfTwoStages
open Catalog

def words : List String := ["ר'", "יהושע", "אומר", "מקנא", "על", "פי", "שנים", "ומשקה", "על", "פי", "שנים"]

abbrev adequate (warning drinking : Nat) : Prop := 2 ≤ warning ∧ 2 ≤ drinking

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 1 = ["יהושע"]) else
  false

theorem textualCase (w d : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 8 = ["מקנא", "על", "פי", "שנים", "ומשקה", "על", "פי", "שנים"]) ∧
    (¬ adequate w d ↔ w ≤ 1 ∨ d ≤ 1) := by
  refine ⟨by decide, ?_⟩
  unfold adequate
  omega

theorem consequence (w d : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 8 = ["מקנא", "על", "פי", "שנים", "ומשקה", "על", "פי", "שנים"]) ∧
    (w + d = 4 → (adequate w d ↔ w = 2 ∧ d = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold adequate
  omega

end Talmud.WitnessesAtEachOfTwoStages
