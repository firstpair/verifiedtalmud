import VerifiedTalmud.Catalog
/-! 23a:2–4. Compare a deliberate omission with a scheduled signal prevented by circumstances. Only the visible signal is observed. Use the aligned account of Abaye’s objection. One day is already observed and timely notice allows work the following day. -/
namespace Talmud.TwoCostsOfTheBeaconProposals
open Catalog

def paragraph2 : List String := ["וליעביד", "בין", "אמלא", "בין", "אחסר", "וכי", "מקלע", "ר\"ח", "בע\"ש", "לא", "ליעביד", "כלל", "וכיון", "דלא", "עבדינן", "מוצאי", "שבת", "ועבדינן", "אמלא", "מידע", "ידעי", "דחסר", "הוא"]
def paragraph3 : List String := ["אפילו", "הכי", "אתו", "למיטעי", "אמרי", "האי", "מלא", "הוא", "והאי", "דלא", "עבדי", "איתנוסי", "הוא", "דאיתנוסי"]
def paragraph4 : List String := ["וליעביד", "אמלא", "ולא", "ליעביד", "אחסר", "כלל", "אמר", "אביי", "משום", "ביטול", "מלאכה", "לעם", "שני", "ימים:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev visible (scheduled prevented : Bool) := scheduled && !prevented
abbrev daysOff (earlyNotice : Bool) : Nat := if earlyNotice then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 44).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 7 = ["וכי", "מקלע", "ר\"ח", "בע\"ש", "לא", "ליעביד", "כלל"] ∧
     (words.drop 27).take 10 = ["אמרי", "האי", "מלא", "הוא", "והאי", "דלא", "עבדי", "איתנוסי", "הוא", "דאיתנוסי"]) ∧
    (visible false false = visible true true ∧ visible true false ≠ visible true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 37).take 6 = ["וליעביד", "אמלא", "ולא", "ליעביד", "אחסר", "כלל"] ∧
     (words.drop 43).take 8 = ["אמר", "אביי", "משום", "ביטול", "מלאכה", "לעם", "שני", "ימים:"]) ∧
    (daysOff false = 2 ∧ daysOff false - daysOff true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoCostsOfTheBeaconProposals
