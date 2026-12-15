import VerifiedTalmud.Catalog
/-! 58b:1–3. Assume a clapper and count fastening as insufficient alteration. Earlier indicates prior susceptibility. Apply the clapper distinction to a former animal bell. Changed denotes a sufficient physical alteration. -/
namespace Talmud.AChangeOfUseForTheBell
open Catalog

def paragraph1 : List String := ["ושל", "דלת", "טהורה"]
def paragraph2 : List String := ["של", "דלת", "ועשאו", "לבהמה", "טמאה", "של", "בהמה", "ועשאו", "לדלת", "אף", "על", "פי", "שחיברו", "לדלת", "וקבעו", "במסמרים", "טמא", "שכל", "הכלים", "יורדין", "לידי", "טומאתן", "במחשבה", "ואין", "עולין", "מידי", "טומאתן", "אלא", "בשינוי", "מעשה"]
def paragraph3 : List String := ["לא", "קשיא", "הא", "דאית", "ליה", "עינבל", "הא", "דלית", "ליה", "עינבל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev susceptible (clapper earlier animal changed : Bool) := clapper && (animal || (earlier && !changed))

theorem textualCase (a : Bool) :
    ((words.drop 0).take 3 = ["ושל", "דלת", "טהורה"] ∧
     (words.drop 3).take 5 = ["של", "דלת", "ועשאו", "לבהמה", "טמאה"] ∧
     (words.drop 8).take 12 = ["של", "בהמה", "ועשאו", "לדלת", "אף", "על", "פי", "שחיברו", "לדלת", "וקבעו", "במסמרים", "טמא"]) ∧
    (susceptible true false a false = a ∧ susceptible true true a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c m : Bool) :
    ((words.drop 26).take 7 = ["ואין", "עולין", "מידי", "טומאתן", "אלא", "בשינוי", "מעשה"] ∧
     (words.drop 35).take 8 = ["הא", "דאית", "ליה", "עינבל", "הא", "דלית", "ליה", "עינבל"]) ∧
    (susceptible c true false m = true ↔ c = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.AChangeOfUseForTheBell
