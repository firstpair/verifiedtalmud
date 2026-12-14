import VerifiedTalmud.Catalog
/-! 16b:11. The flag selects Ulla’s report. Clauses are numbered from one. Ulla says he disagreed in the first case as well. -/
namespace Talmud.YehudaDisputesFirstClause
open Catalog

def words : List String := ["וליפלוג", "נמי", "רבי", "יהודה", "ברישא", "הא", "אתמר", "עלה", "אמר", "עולא", "חלוק", "היה", "רבי", "יהודה", "אף", "בראשונה"]

abbrev disputes (ulla : Bool) (clause : Nat) : Bool := if ulla then true else clause != 1

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 9).take 1 = ["עולא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 3 = ["רבי", "יהודה", "ברישא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["וליפלוג", "נמי", "רבי", "יהודה", "ברישא"]) ∧
    (disputes u 1 = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 8 = ["אמר", "עולא", "חלוק", "היה", "רבי", "יהודה", "אף", "בראשונה"]) ∧
    (disputes true 1 = true ∧ disputes true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudaDisputesFirstClause
