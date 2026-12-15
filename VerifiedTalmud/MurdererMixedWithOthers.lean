import VerifiedTalmud.Catalog
/-! 79b:6. The first tanna exempts all of them from execution. Rabbi Yehuda (ר׳ יהודה, the Tanna) disagrees. The flags mark an identified murderer and Rabbi Yehuda’s view. They are all placed in a vaulted chamber. -/
namespace Talmud.MurdererMixedWithOthers
open Catalog

def words : List String := ["מתני׳", "רוצח", "שנתערב", "באחרים", "כולן", "פטורין", "ר'", "יהודה", "אומר", "כונסין", "אותן", "לכיפה"]

abbrev outcome (identified yehudaView : Bool) : String := if identified then "executed" else if yehudaView then "confined" else "exempt"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["יהודה", "אומר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 5 = ["רוצח", "שנתערב", "באחרים", "כולן", "פטורין"]) ∧
    (outcome false false = "exempt" ∧ outcome true y = "executed") := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 3 = ["כונסין", "אותן", "לכיפה"]) ∧
    (outcome false true = "confined") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MurdererMixedWithOthers
