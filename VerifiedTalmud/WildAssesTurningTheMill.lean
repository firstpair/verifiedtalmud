import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16b:8. Order transmission from informant to hearer. The household has a separate name. Treat the wild ass as a large beast and record only the reported grinding work. -/
namespace Talmud.WildAssesTurningTheMill
open Catalog

def words : List String := ["וחיה", "גסה", "מיהת", "מאי", "מלאכה", "עבדא", "אמר", "אביי", "אמר", "לי", "מר", "יהודה", "דבי", "מר", "יוחני", "טחני", "ריחים", "בערודי"]

abbrev transmission := («mar-yehuda»,«abaye»)
abbrev household := «mar-yohani»
inductive Beast where | wildAss | other deriving DecidableEq
abbrev reportedWork (b : Beast) := b = .wildAss

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 2 = ["אמר", "אביי"]) else
  if p = «mar-yehuda» then decide ((words.drop 10).take 2 = ["מר", "יהודה"]) else
  if p = «mar-yohani» then decide ((words.drop 13).take 2 = ["מר", "יוחני"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «mar-yehuda» = true ∧
     inPassage «mar-yohani» = true ∧
     (words.drop 6).take 9 = ["אמר", "אביי", "אמר", "לי", "מר", "יהודה", "דבי", "מר", "יוחני"]) ∧
    (transmission.1 ≠ household ∧ transmission.2 ≠ household ∧ transmission.1 ≠ transmission.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «mar-yehuda» = true ∧
     inPassage «mar-yohani» = true ∧
     (words.drop 0).take 6 = ["וחיה", "גסה", "מיהת", "מאי", "מלאכה", "עבדא"] ∧
     (words.drop 15).take 3 = ["טחני", "ריחים", "בערודי"]) ∧
    (¬ (∀ b, ¬ reportedWork b)) := by
  refine ⟨by decide, ?_⟩
  intro h; exact h .wildAss rfl

end Talmud.WildAssesTurningTheMill
