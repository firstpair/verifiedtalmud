import VerifiedTalmud.Catalog
/-! 49a:9–10. The first flag marks fine flax waste, the second Rabbi Yehuda’s view. The baraita settles that his prohibition bears on the fine flax. Rabbi Yehuda forbids fine flax because it is like dung, which adds heat; the first tanna permits it. -/
namespace Talmud.FineFlaxIsLikeDung
open Catalog

def paragraph9 : List String := ["בנסורת", "של", "חרשין", "וכו':", "איבעיא", "להו", "רבי", "יהודה", "אנסורת", "של", "חרשין", "קאי", "או", "אנעורת", "של", "פשתן", "קאי"]
def paragraph10 : List String := ["ת\"ש", "דתניא", "רבי", "יהודה", "אומר", "נעורת", "של", "פשתן", "דקה", "הרי", "הוא", "כזבל", "ש\"מ", "אנעורת", "של", "פשתן", "קאי", "ש\"מ:"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayInsulate (fineFlax yehudaView : Bool) : Bool := !(fineFlax && yehudaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["רבי", "יהודה", "אנסורת", "של", "חרשין", "קאי"]) ∧
    (mayInsulate true true = false ∧ mayInsulate false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 3 = ["הרי", "הוא", "כזבל"]) ∧
    (mayInsulate f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FineFlaxIsLikeDung
