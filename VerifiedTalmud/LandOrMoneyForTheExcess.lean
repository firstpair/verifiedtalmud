import VerifiedTalmud.Catalog
/-! 103b:4–5. The flag marks a sale “more or less”; the number is the shortfall or excess in quarter-kav per seah. Within a quarter-kav per seah such a sale stands. Amounts are in quarter-kav: nine kav in a field is thirty-six, half a kav in a garden is two, and Rabbi Akiva’s quarter-kav is one. -/
namespace Talmud.LandOrMoneyForTheExcess
open Catalog

def paragraph4 : List String := ["מתני׳", "בית", "כור", "עפר", "אני", "מוכר", "לך", "מדה", "בחבל", "פיחת", "כל", "שהוא", "ינכה", "הותיר", "כל", "שהוא", "יחזיר", "ואם", "אמר", "הן", "חסר", "הן", "יתר", "אפילו", "פיחת", "רובע", "לסאה", "או", "הותיר", "רובע", "לסאה", "הגיעו", "יותר", "מכאן", "יעשה", "חשבון"]
def paragraph5 : List String := ["מה", "הוא", "מחזיר", "לו", "מעות", "ואם", "רצה", "מחזיר", "לו", "קרקע", "ולמה", "אמרו", "מחזיר", "לו", "מעות", "לייפות", "כחו", "של", "מוכר", "שאם", "שייר", "בשדה", "בית", "תשעה", "קבין", "ובגינה", "בית", "חצי", "קב", "וכדברי", "ר'", "עקיבא", "בית", "רובע", "מחזיר", "לו", "את", "הקרקע", "לא", "את", "הרובע", "בלבד", "הוא", "מחזיר", "אלא", "את", "כל", "המותר:"]

def words : List String := paragraph4 ++ paragraph5
abbrev adjusts (approximate : Bool) (diffQuarterKavPerSeah : Nat) : Bool := if approximate then decide (diffQuarterKavPerSeah > 1) else decide (diffQuarterKavPerSeah > 0)
abbrev landReturned (garden akiva : Bool) (excessQuarterKav : Nat) : Bool := decide (excessQuarterKav ≥ (if garden then (if akiva then 1 else 2) else 36))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 67).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 8 = ["פיחת", "כל", "שהוא", "ינכה", "הותיר", "כל", "שהוא", "יחזיר"]) ∧
    (adjusts false 1 = true ∧ adjusts true 1 = false ∧ adjusts true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 58).take 7 = ["בית", "תשעה", "קבין", "ובגינה", "בית", "חצי", "קב"]) ∧
    (landReturned false false 36 = true ∧ landReturned true false 1 = false ∧ landReturned true true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandOrMoneyForTheExcess
