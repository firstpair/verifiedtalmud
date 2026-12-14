import VerifiedTalmud.Catalog
/-! 34a:18. Shimon ben Shetaḥ reports what he alone saw. The requirement of two witnesses is quoted in the continuation. The accusation names two possible killers and the speaker knows that he is not one. -/
namespace Talmud.ShetachRuinWitness
open Catalog

def words : List String := ["דתניא", "אר\"ש", "בן", "שטח", "אראה", "בנחמה", "אם", "לא", "ראיתי", "אחד", "שרץ", "אחר", "חבירו", "לחורבה", "ורצתי", "אחריו", "ומצאתי", "סייף", "בידו", "ודם", "מטפטף", "והרוג", "מפרפר", "אמרתי", "לו", "רשע", "מי", "הרגו", "לזה", "או", "אני", "או", "אתה"]

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-shetach» then decide ((words.drop 2).take 2 = ["בן", "שטח"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «shimon-b-shetach» = true ∧
     (words.drop 8).take 8 = ["ראיתי", "אחד", "שרץ", "אחר", "חבירו", "לחורבה", "ורצתי", "אחריו"]) ∧
    (w = 1 → ¬ (2 ≤ w)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Nat) :
    (inPassage «shimon-b-shetach» = true ∧
     (words.drop 26).take 7 = ["מי", "הרגו", "לזה", "או", "אני", "או", "אתה"]) ∧
    (c = 2 → c - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShetachRuinWitness
