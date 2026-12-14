import VerifiedTalmud.Catalog
/-! 152a:16. The flag marks a dead man with mourners. When there are none, ten people go and sit in his place to receive comfort. A man died there who had no comforters, the case the rule addresses, so ten people were needed. -/
namespace Talmud.TenComfortersForTheLonelyDead
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "מת", "שאין", "לו", "מנחמין", "הולכין", "י'", "בני", "אדם", "ויושבין", "במקומו", "ההוא", "דשכיב", "בשבבותיה", "דרב", "יהודה", "לא", "היו", "לו", "מנחמין"]

abbrev comforters (hasMourners : Bool) : Nat := if hasMourners then 0 else 10

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 2 = ["ויושבין", "במקומו"]) ∧
    (comforters false = 10 ∧ comforters true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 18).take 4 = ["לא", "היו", "לו", "מנחמין"]) ∧
    (comforters false ≠ 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenComfortersForTheLonelyDead
