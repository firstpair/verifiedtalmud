import VerifiedTalmud.Catalog
/-! 27a:15–18. A guilt-offering ram must be worth two sela. The flag says whether an increase in value while consecrated counts toward atonement; the dilemma is between the two answers for a ram that cost one sela and is now worth two. First flag: the animal is the offspring of the thanks offering; second: it is offered before the owner has atoned through the mother. Rabbi Ḥanina reports in his name that the offspring needs loaves only before atonement, so the Gemara infers that Rabbi Yoḥanan holds that a person atones with the enhancement of consecrated property. The Rabbi Ḥanina who sent the report is left unnamed, since the paragraph does not settle which Ḥanina he is. -/
namespace Talmud.EnhancedRamAndTheThanksOffspring
open Catalog

def paragraph15 : List String := ["בעי", "רבי", "אלעזר", "אדם", "מתכפר", "בשבח", "הקדש", "או", "לא", "א\"ר", "יוחנן", "כמה", "שנים", "גדל", "זה", "בינינו", "ולא", "שמע", "הלכה", "זו", "ממני"]
def paragraph16 : List String := ["מכלל", "דא\"ר", "יוחנן", "אין", "ועל", "הדא", "אמרה", "דתנן", "ולד", "תודה", "ותמורתה", "וכן", "המפריש", "תודתו", "ואבדה", "והפריש", "אחרת", "תחתיה", "אין", "טעונה", "לחם"]
def paragraph17 : List String := ["ושלח", "ר'", "חנינא", "משמיה", "דר'", "יוחנן", "לא", "שנו", "אלא", "לאחר", "כפרה", "דולד", "אין", "טעון", "לחם"]
def paragraph18 : List String := ["אבל", "לפני", "כפרה", "טעון", "לחם", "אלמא", "קסבר", "מתכפר", "בשבח", "הקדש"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev validRam (costSela worthSela : Nat) (enhancementCounts : Bool) : Bool := if enhancementCounts then decide (worthSela ≥ 2) else decide (costSela ≥ 2)
abbrev needsLoaves (isOffspring beforeAtonement : Bool) : Bool := !isOffspring || beforeAtonement

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["בעי", "רבי", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 6 = ["אדם", "מתכפר", "בשבח", "הקדש", "או", "לא"]) ∧
    (validRam 1 2 true = true ∧ validRam 1 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 57).take 5 = ["אבל", "לפני", "כפרה", "טעון", "לחם"]) ∧
    (needsLoaves true b = b ∧ needsLoaves false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.EnhancedRamAndTheThanksOffspring
