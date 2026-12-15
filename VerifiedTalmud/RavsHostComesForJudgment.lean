import VerifiedTalmud.Catalog
/-! 7b:19. The first flag says the litigant is the judge’s host, the second that he brings a case. The host confirms he is Rav’s host and has a case; Rav then disqualifies himself, as the next lines relate. Only when the litigant is his host and comes with a case. -/
namespace Talmud.RavsHostComesForJudgment
open Catalog

def words : List String := ["אושפיזכניה", "דרב", "אתא", "לקמיה", "לדינא", "אמר", "לו", "לאו", "אושפיזכני", "את", "אמר", "לו", "אין", "אמר", "ליה", "דינא", "אית", "לי", "אמר", "ליה"]

abbrev disqualified (isHost hasCase : Bool) : Bool := isHost && hasCase

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["לאו", "אושפיזכני", "את", "אמר", "לו", "אין"]) ∧
    (disqualified true true = true ∧ disqualified false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 15).take 3 = ["דינא", "אית", "לי"]) ∧
    (disqualified a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavsHostComesForJudgment
