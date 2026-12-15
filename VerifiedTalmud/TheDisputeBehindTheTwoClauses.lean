import VerifiedTalmud.Catalog
/-! 23a:5. The answer signals a dispute rather than treating the clauses as one unqualified position. The aligned text identifies the standalone title as Rabbi Yehuda HaNasi. The clause does not specify the allocation of the two rulings. -/
namespace Talmud.TheDisputeBehindTheTwoClauses
open Catalog

def words : List String := ["הא", "קמשמע", "לן", "דבר", "זה", "מחלוקת", "רבי", "ורבנן"]

abbrev classification := words.drop 3
abbrev parties := words.drop 6

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 6).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["הא", "קמשמע", "לן", "דבר", "זה", "מחלוקת"]) ∧
    (classification.take 3 = ["דבר","זה","מחלוקת"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 3 = ["מחלוקת", "רבי", "ורבנן"]) ∧
    (parties = ["רבי","ורבנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDisputeBehindTheTwoClauses
