import VerifiedTalmud.Catalog
/-! 82a:7. They have no trade, yet they earn their livelihood without anguish. The first flag is a human; the second that he has sinned. I was created to serve my Maker and should earn without anguish all the more, but I have done evil and forfeited my livelihood. -/
namespace Talmud.LivelihoodWithoutAnguish
open Catalog

def words : List String := ["רבי", "שמעון", "בן", "אלעזר", "אומר", "ראית", "מימיך", "חיה", "ועוף", "שיש", "להם", "אומנות", "והן", "מתפרנסין", "שלא", "בצער", "והלא", "לא", "נבראו", "אלא", "לשמשני", "ואני", "נבראתי", "לשמש", "את", "קוני", "אינו", "דין", "שאתפרנס", "שלא", "בצער", "אלא", "שהורעתי", "מעשי", "וקפחתי", "את", "פרנסתי"]

abbrev livelihoodEasy (isHuman sinned : Bool) : Bool := !isHuman || !sinned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 0).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 12).take 4 = ["והן", "מתפרנסין", "שלא", "בצער"]) ∧
    (livelihoodEasy false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 31).take 6 = ["אלא", "שהורעתי", "מעשי", "וקפחתי", "את", "פרנסתי"]) ∧
    (livelihoodEasy h false = true ∧ livelihoodEasy true true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LivelihoodWithoutAnguish
