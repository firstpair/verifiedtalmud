import VerifiedTalmud.Catalog
/-! 28b:8–9. Then one who sleeps in the sukka on the Eighth Day should be flogged for adding to the mitzva. The flags are Rava’s rule on time and that the act falls within the mitzva’s time; without Rava’s rule the sleeper violates. One transgresses by adding to a mitzva only within its time; the Eighth Day is outside the time of the sukka. -/
namespace Talmud.SleepingInTheSukkaOnTheEighth
open Catalog

def paragraph8 : List String := ["א\"ל", "אביי", "אלא", "מעתה", "הישן", "בשמיני", "בסוכה", "ילקה"]
def paragraph9 : List String := ["אמר", "לו", "שאני", "אומר", "מצות", "אינו", "עובר", "עליהן", "אלא", "בזמנן"]

def words : List String := paragraph8 ++ paragraph9
abbrev violatesAddition (ravaRule withinTime : Bool) : Bool := !ravaRule || withinTime

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 3 = ["אביי", "אלא", "מעתה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 4 = ["הישן", "בשמיני", "בסוכה", "ילקה"]) ∧
    (violatesAddition false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 12).take 6 = ["מצות", "אינו", "עובר", "עליהן", "אלא", "בזמנן"]) ∧
    (violatesAddition true false = false ∧ violatesAddition true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SleepingInTheSukkaOnTheEighth
