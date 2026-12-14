import VerifiedTalmud.Catalog
/-! 113b:17. The first flag marks that her days of ritually pure blood have ended, the second that she has since waited the interval. Until then she is forbidden, lest she see impure blood. Rav says she waits an onah, a set interval; once it has passed she is permitted. -/
namespace Talmud.WaitingAnOnahAfterPureBlood
open Catalog

def words : List String := ["והיושבת", "על", "דם", "טהור", "אסורה", "לשמש", "עד", "כמה", "אמר", "רב", "עונה"]

abbrev mayResume (pureDaysEnded waitedOnah : Bool) : Bool := !pureDaysEnded || waitedOnah

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["והיושבת", "על", "דם", "טהור", "אסורה", "לשמש"]) ∧
    (mayResume true w = w ∧ mayResume false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 6).take 5 = ["עד", "כמה", "אמר", "רב", "עונה"]) ∧
    (mayResume true true = true ∧ mayResume true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaitingAnOnahAfterPureBlood
