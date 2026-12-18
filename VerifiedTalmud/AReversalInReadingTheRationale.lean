import VerifiedTalmud.Catalog
/-! 115a:11. True denotes deriving a legal conclusion from the reason for a verse. This is the distribution under challenge. Reverse both truth values without changing the names. The question itself does not resolve the competing reports. -/
namespace Talmud.AReversalInReadingTheRationale
open Catalog

def words : List String := ["למימרא", "דר'", "יהודה", "לא", "דריש", "טעמא", "דקרא", "ור\"ש", "דריש", "טעמא", "דקרא", "והא", "איפכא", "שמעינן", "להו"]

abbrev reading1225 (reversed : Bool) := [(«rabbi-yehudah-b-ilai»,reversed),(«shimon-bar-yochai»,!reversed)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["דר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 1 = ["ור\"ש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 11 = ["למימרא", "דר'", "יהודה", "לא", "דריש", "טעמא", "דקרא", "ור\"ש", "דריש", "טעמא", "דקרא"]) ∧
    (reading1225 false = [(«rabbi-yehudah-b-ilai»,false),(«shimon-bar-yochai»,true)] ∧ «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 4 = ["והא", "איפכא", "שמעינן", "להו"]) ∧
    ((reading1225 r).map Prod.fst = (reading1225 (!r)).map Prod.fst ∧ (reading1225 r).map Prod.snd = ((reading1225 (!r)).map Prod.snd).reverse) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AReversalInReadingTheRationale
