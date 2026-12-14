import VerifiedTalmud.Catalog
/-! 11b:2–5. Priests in the Levites’ service and Levites in the priests’ incur death; Levites in one another’s service only a warning. Penalty 2 is death, 1 a warning. He incurs death as a “stranger” to that service; a singer who served as a gatekeeper incurs only a warning, as the baraita brought against him states. -/
namespace Talmud.SingerWhoServedAsAnotherSinger
open Catalog

def paragraph2 : List String := ["רבי", "יונתן", "אמר", "מהכא", "(במדבר", "יח,", "ג)", "ולא", "ימותו", "גם", "הם", "גם", "אתם", "מה", "אתם", "בעבודת", "מזבח", "אף", "הם", "בעבודת", "מזבח"]
def paragraph3 : List String := ["תניא", "נמי", "הכי", "ולא", "ימותו", "גם", "הם", "גם", "אתם", "אתם", "בשלהם", "והם", "בשלכם", "במיתה", "הם", "בשלהם", "אינן", "במיתה", "אלא", "באזהרה"]
def paragraph4 : List String := ["אמר", "אביי", "נקיטינן", "משורר", "ששיער", "בשל", "חבירו", "במיתה", "שנאמר", "(במדבר", "ג,", "לח)", "והחונים", "לפני", "המשכן", "קדמה", "לפני", "אהל", "מועד", "וגו'", "והזר", "הקרב", "יומת", "מאי", "זר", "אילימא", "זר", "ממש", "הכתיב", "חדא", "זימנא", "אלא", "לאו", "זר", "דאותה", "עבודה:"]
def paragraph5 : List String := ["מיתיבי", "משורר", "ששיער", "ומשוער", "ששורר", "אינן", "במיתה", "אלא", "באזהרה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev baraitaPenalty (crossesPriestBoundary withinLevites : Bool) : Nat := if crossesPriestBoundary then 2 else if withinLevites then 1 else 0
abbrev abayePenalty (sameTask anotherLevitesPost : Bool) : Nat := if sameTask && anotherLevitesPost then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 1).take 1 = ["יונתן"]) else
  if p = «abaye» then decide ((words.drop 42).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 30).take 5 = ["אתם", "בשלהם", "והם", "בשלכם", "במיתה"]) ∧
    (baraitaPenalty true false = 2 ∧ baraitaPenalty false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 44).take 5 = ["משורר", "ששיער", "בשל", "חבירו", "במיתה"]) ∧
    (abayePenalty true true = 2 ∧ abayePenalty false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SingerWhoServedAsAnotherSinger
