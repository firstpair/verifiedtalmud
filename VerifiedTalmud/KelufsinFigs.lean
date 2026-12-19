import VerifiedTalmud.Catalog
/-! 50b:8. Not eating the other. A kind of fig. -/
namespace Talmud.KelufsinFigs
open Catalog

def words : List String := ["תנן", "התם", "היה", "עושה", "בכלופסין", "לא", "יאכל", "בבנות", "שבע", "בבנות", "שבע", "לא", "יאכל", "בכלופסין", "מאי", "כלופסין", "מינא", "דתאיני", "דעבדין", "מנהון", "לפדי"]

abbrev separate3788 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 7 = ["היה", "עושה", "בכלופסין", "לא", "יאכל", "בבנות", "שבע"]) ∧
    (separate3788 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["מאי", "כלופסין", "מינא", "דתאיני"]) ∧
    (separate3788 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KelufsinFigs
