import VerifiedTalmud.Catalog
/-! 43b:13–15. The first flag says the person touches the semen rather than emitting it, the second that there is a lentil-bulk. In the name of Rabbi Elazar son of Rabbi Shimon (ר"א בר"ש, as the English reads it): any amount for the emitter, a lentil-bulk for one who touches. Rav Ḥanilai, who reports it, has no exact catalog entry and is left unnamed. The baraita’s “any amount” refers to the emitter; only one who touches less than a lentil-bulk stays pure. -/
namespace Talmud.SemenForEmitterAnyAmountForTouchingLentil
open Catalog

def paragraph13 : List String := ["אמר", "רב", "חנילאי", "משום", "ר\"א", "בר\"ש", "שכבת", "זרע", "לרואה", "במשהו", "לנוגע", "בכעדשה", "והאנן", "מטמאין", "בכל", "שהן", "תנן", "מאי", "לאו", "לנוגע", "לא", "לרואה"]
def paragraph14 : List String := ["ת\"ש", "חומר", "בשכבת", "זרע", "מבשרץ", "וחומר", "בשרץ", "מבשכבת", "זרע", "חומר", "בשרץ", "שהשרץ", "אין", "חלוקה", "טומאתו", "מה", "שאין", "כן", "בשכבת", "זרע", "חומר", "בשכבת", "זרע", "שהשכבת", "זרע", "מטמא", "בכל", "שהוא", "מה", "שאין", "כן", "בשרץ"]
def paragraph15 : List String := ["מאי", "לאו", "לנוגע", "לא", "לרואה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev impureBySemen (isToucher lentilBulk : Bool) : Bool := !isToucher || lentilBulk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 4).take 2 = ["ר\"א", "בר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 6).take 6 = ["שכבת", "זרע", "לרואה", "במשהו", "לנוגע", "בכעדשה"]) ∧
    (impureBySemen false false = true ∧ impureBySemen true false = false ∧ impureBySemen true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 17).take 5 = ["מאי", "לאו", "לנוגע", "לא", "לרואה"]) ∧
    (impureBySemen a b = false ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SemenForEmitterAnyAmountForTouchingLentil
