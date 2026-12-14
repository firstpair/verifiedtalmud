import VerifiedTalmud.Catalog
/-! 107b:12–13. On the first side of Rami bar Ḥama’s question the money itself is liable for double payment, so he is exempt from the fifth whatever the oath; the first flag marks that side. The second oath, on a loss claim, creates no double payment; so he is exempt from the fifth only if the money is what exempts him. -/
namespace Talmud.FifthAfterTheftAndLossOaths
open Catalog

def paragraph12 : List String := ["בעי", "רמי", "בר", "חמא", "ממון", "המחייבו", "כפל", "פוטרו", "מן", "החומש", "או", "דלמא", "שבועה", "המחייבתו", "כפל", "פוטרתו", "מן", "החומש"]
def paragraph13 : List String := ["היכי", "דמי", "כגון", "שטען", "טענת", "גנב", "ונשבע", "וחזר", "וטען", "טענת", "אבד", "ונשבע"]

def words : List String := paragraph12 ++ paragraph13
abbrev exemptFromFifth (moneyView oathCreatesDouble : Bool) := if moneyView then true else oathCreatesDouble

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 4 = ["רמי", "בר", "חמא", "ממון"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 4).take 6 = ["ממון", "המחייבו", "כפל", "פוטרו", "מן", "החומש"]) ∧
    (exemptFromFifth true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (m : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 25).take 5 = ["וחזר", "וטען", "טענת", "אבד", "ונשבע"]) ∧
    (exemptFromFifth m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FifthAfterTheftAndLossOaths
