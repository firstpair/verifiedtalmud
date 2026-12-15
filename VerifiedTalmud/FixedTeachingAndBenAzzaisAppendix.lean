import VerifiedTalmud.Catalog
/-! 25a:11. Represent the two hearings as consecutive entries in the order described. Compare the prefix after appending with the prefix after reversing the two hearings. -/
namespace Talmud.FixedTeachingAndBenAzzaisAppendix
open Catalog

def words : List String := ["תנא", "שמעה", "לדרבי", "וקבעה", "ושמעה", "לדבן", "עזאי", "ותני", "ומשנה", "לא", "זזה", "ממקומה"]

abbrev fixedPart := [«rabi»]
abbrev taught := fixedPart ++ [«shimon-b-azzai»]

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["לדרבי"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 5).take 2 = ["לדבן", "עזאי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 1).take 7 = ["שמעה", "לדרבי", "וקבעה", "ושמעה", "לדבן", "עזאי", "ותני"]) ∧
    (taught.drop fixedPart.length = [«shimon-b-azzai»] ∧ taught.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 8).take 4 = ["ומשנה", "לא", "זזה", "ממקומה"]) ∧
    (taught.take 1 = fixedPart ∧ taught.reverse.take 1 ≠ fixedPart) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FixedTeachingAndBenAzzaisAppendix
