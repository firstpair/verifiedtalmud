import VerifiedTalmud.Catalog
/-! 8b:2–3. Restrict Rabbah’s distinction to stove ash for covering blood. Whatever the assessment of the hole under Rabbi Abba’s approach, holding it constant cannot distinguish the cases. -/
namespace Talmud.StoveAshAndCertaintyOfDuty
open Catalog

def paragraph2 : List String := ["אלא", "אמר", "רבה", "אפר", "כירה", "מוכן", "לודאי", "ואין", "מוכן", "לספק"]
def paragraph3 : List String := ["לספק", "מאי", "טעמא", "לא", "דקא", "עביד", "גומא", "ודאי", "נמי", "קא", "עביד", "גומא", "אלא", "כדר'", "אבא", "הכא", "נמי", "כדר'", "אבא"]

def words : List String := paragraph2 ++ paragraph3
abbrev ashReady (definite : Bool) := definite
abbrev holeOnly (hole : Bool) := !hole

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 1 = ["רבה"]) else
  if p = «rabbi-abba» then decide ((words.drop 23).take 2 = ["כדר'", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 0).take 10 = ["אלא", "אמר", "רבה", "אפר", "כירה", "מוכן", "לודאי", "ואין", "מוכן", "לספק"]) ∧
    (ashReady true = true ∧ ashReady false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 14).take 8 = ["דקא", "עביד", "גומא", "ודאי", "נמי", "קא", "עביד", "גומא"] ∧
     (words.drop 22).take 7 = ["אלא", "כדר'", "אבא", "הכא", "נמי", "כדר'", "אבא"]) ∧
    (¬ (holeOnly h = ashReady true ∧ holeOnly h = ashReady false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.StoveAshAndCertaintyOfDuty
