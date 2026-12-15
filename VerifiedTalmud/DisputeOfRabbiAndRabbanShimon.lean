import VerifiedTalmud.Catalog
/-! 23b:15. The Gemara suggests they disagree as Rabbi and Rabban Shimon ben Gamliel do. Rabban Shimon ben Gamliel is taken to be the Tanna Rabban Shimon ben Gamliel II, Rabbi's father. Two: Rabbi and Rabban Shimon ben Gamliel. -/
namespace Talmud.DisputeOfRabbiAndRabbanShimon
open Catalog

def words : List String := ["נימא", "בפלוגתא", "דרבי", "ורבן", "שמעון", "בן", "גמליאל", "קמיפלגי"]

abbrev disputants : List Person := [«rabi», «rabban-shimon-b-gamliel-(ii)»]

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["דרבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 3).take 4 = ["ורבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 6 = ["בפלוגתא", "דרבי", "ורבן", "שמעון", "בן", "גמליאל"]) ∧
    («rabi» ∈ disputants ∧ «rabban-shimon-b-gamliel-(ii)» ∈ disputants) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 1 = ["נימא"]) ∧
    (disputants.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisputeOfRabbiAndRabbanShimon
