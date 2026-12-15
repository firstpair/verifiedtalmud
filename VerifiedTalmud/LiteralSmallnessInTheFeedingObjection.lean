import VerifiedTalmud.Catalog
/-! 155a:12. Compare actual size with delicacy as the criterion in Rabbi Yehuda’s clause. The opening contrast motivates size. Preserve the unresolved objection without treating it as a final refutation. -/
namespace Talmud.LiteralSmallnessInTheFeedingObjection
open Catalog

def words : List String := ["הא", "מדקתני", "רישא", "בין", "דקה", "ובין", "גסה", "מכלל", "דרבי", "יהודה", "דקה", "דקה", "ממש", "קאמר", "קשיא"]

abbrev qualifies (literal small delicate : Bool) := if literal then small else delicate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 4 = ["בין", "דקה", "ובין", "גסה"] ∧
     (words.drop 8).take 6 = ["דרבי", "יהודה", "דקה", "דקה", "ממש", "קאמר"]) ∧
    (qualifies true s d ≠ qualifies false s d ↔ s ≠ d) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 5 = ["דקה", "דקה", "ממש", "קאמר", "קשיא"]) ∧
    (qualifies true false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LiteralSmallnessInTheFeedingObjection
