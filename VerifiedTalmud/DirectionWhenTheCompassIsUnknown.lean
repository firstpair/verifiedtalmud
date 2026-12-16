import VerifiedTalmud.Catalog
/-! 30a:8. Blindness and inability to establish direction are listed separately. The same inward orientation is given in both cases. Other rules of orientation are outside this clause. -/
namespace Talmud.DirectionWhenTheCompassIsUnknown
open Catalog

def words : List String := ["ת\"ר", "סומא", "ומי", "שאינו", "יכול", "לכוין", "את", "הרוחות", "יכוין", "לבו", "כנגד", "אביו", "שבשמים", "שנא'", "(מלכים", "א", "ח,", "לה)", "והתפללו", "אל", "ה'"]

abbrev focus394 (blind disoriented : Bool) := if blind || disoriented then some "Father in Heaven" else none

theorem textualCase (b d : Bool) :
    ((words.drop 1).take 7 = ["סומא", "ומי", "שאינו", "יכול", "לכוין", "את", "הרוחות"]) ∧
    ((focus394 b d).isSome = true ↔ b = true ∨ d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (b : Bool) :
    ((words.drop 8).take 5 = ["יכוין", "לבו", "כנגד", "אביו", "שבשמים"]) ∧
    (focus394 b true = some "Father in Heaven") := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DirectionWhenTheCompassIsUnknown
