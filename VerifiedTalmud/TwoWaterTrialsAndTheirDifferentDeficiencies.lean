import VerifiedTalmud.Catalog
/-! 15a:19–20. At Mara water is present but cannot be drunk. At Rephidim there is no water to drink. Neither supplies usable water in the model. Keep presence fixed. Changing quality can resolve the first deficiency only when there is water. -/
namespace Talmud.TwoWaterTrialsAndTheirDifferentDeficiencies
open Catalog

def paragraph19 : List String := ["שנים", "במים", "במרה", "וברפידים", "במרה", "דכתיב", "(שמות", "טו,", "כג)", "ויבואו", "מרתה", "ולא", "יכלו", "לשתות", "וכתיב", "(שמות", "יז,", "ג)", "וילן", "העם", "על", "משה"]
def paragraph20 : List String := ["ברפידים", "דכתיב", "(שמות", "יז,", "א)", "ויחנו", "ברפידים", "ואין", "מים", "לשתות", "וכתיב", "(שמות", "יז,", "ב)", "וירב", "העם", "עם", "משה"]

def words : List String := paragraph19 ++ paragraph20
abbrev usable105 (present drinkable : Bool) := present && drinkable

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 21).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 0).take 4 = ["שנים", "במים", "במרה", "וברפידים"] ∧
     (words.drop 11).take 3 = ["ולא", "יכלו", "לשתות"] ∧
     (words.drop 29).take 3 = ["ואין", "מים", "לשתות"]) ∧
    (usable105 true false = false ∧ usable105 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 2).take 1 = ["במרה"] ∧
     (words.drop 11).take 3 = ["ולא", "יכלו", "לשתות"] ∧
     (words.drop 22).take 2 = ["ברפידים", "דכתיב"] ∧
     (words.drop 29).take 3 = ["ואין", "מים", "לשתות"] ∧
     (words.drop 36).take 4 = ["וירב", "העם", "עם", "משה"]) ∧
    (usable105 p true ≠ usable105 p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoWaterTrialsAndTheirDifferentDeficiencies
