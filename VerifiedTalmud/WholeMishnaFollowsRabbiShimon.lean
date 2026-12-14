import VerifiedTalmud.Catalog
/-! 44a:14. The flag marks the clause on agency. The whole mishna is Rabbi Shimon’s, taken as the Tanna shimon-bar-yochai. On agency he holds like Rabbi Yehuda (bar Il’ai): only the father appoints an agent. -/
namespace Talmud.WholeMishnaFollowsRabbiShimon
open Catalog

def words : List String := ["אלא", "כולה", "ר'", "שמעון", "היא", "ובשליחות", "סבר", "לה", "כרבי", "יהודה"]

abbrev authority (agencyClause : Bool) : Person := if agencyClause then «rabbi-yehudah-b-ilai» else «shimon-bar-yochai»

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["ר'", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["אלא", "כולה", "ר'", "שמעון", "היא"]) ∧
    (authority false = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["ובשליחות", "סבר", "לה", "כרבי", "יהודה"]) ∧
    (authority true = «rabbi-yehudah-b-ilai» ∧ authority true ≠ authority false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WholeMishnaFollowsRabbiShimon
