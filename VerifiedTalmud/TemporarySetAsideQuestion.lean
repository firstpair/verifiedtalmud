import VerifiedTalmud.Catalog
/-! 26b:9. Hillel asks Rava about two rules for something set aside for part of Shabbat. When the object is fit both at dusk and at the end, only an intervening loss can separate the rules. Both rules exclude an object unfit at dusk and agree on a continuously fit object. This models the question before an answer is given. -/
namespace Talmud.TemporarySetAsideQuestion
open Catalog

def words : List String := ["בעי", "מיניה", "הלל", "מרבא", "יש", "מוקצה", "לחצי", "שבת", "או", "אין", "מוקצה", "לחצי", "שבת", "היכי", "דמי", "אי", "דאחזי", "בין", "השמשות", "אחזי", "אי", "דלא", "אחזי", "לא", "אחזי"]

def free (strict dusk interruption restored : Bool) :=
  dusk && restored && !(strict && interruption)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["מרבא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 9 = ["יש", "מוקצה", "לחצי", "שבת", "או", "אין", "מוקצה", "לחצי", "שבת"]) ∧
    (free true true x true ≠ free false true x true ↔ x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (b i r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 10 = ["אי", "דאחזי", "בין", "השמשות", "אחזי", "אי", "דלא", "אחזי", "לא", "אחזי"]) ∧
    (free b false i r = false ∧ free b true false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases i <;> cases r <;> decide

end Talmud.TemporarySetAsideQuestion
