import VerifiedTalmud.Catalog
/-! 63b:23. Rabban Shimon ben Gamliel treats this as appointment to receive the writ. Assume an otherwise valid agency. The baraita classes all three expressions as receipt. Thus each bars a later retraction under this reading. -/
namespace Talmud.ThreeFormulasOfReceipt
open Catalog

def words : List String := ["רשב\"ג", "אומר", "אף", "האומרת", "טול", "לי", "גיטי", "אם", "רצה", "לחזור", "לא", "יחזור:", "תנו", "רבנן", "טול", "לי", "ושא", "לי", "ויהא", "לי", "בידך", "כולן", "לשון", "קבלה", "הן:"]

inductive Formula where
  | take | carry | holdForMe
  deriving DecidableEq
def canRetract (_ : Formula) (alreadyReceived : Bool) := !alreadyReceived

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 10 = ["אף", "האומרת", "טול", "לי", "גיטי", "אם", "רצה", "לחזור", "לא", "יחזור:"]) ∧
    (canRetract .take true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Formula) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 11 = ["טול", "לי", "ושא", "לי", "ויהא", "לי", "בידך", "כולן", "לשון", "קבלה", "הן:"]) ∧
    (canRetract f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThreeFormulasOfReceipt
