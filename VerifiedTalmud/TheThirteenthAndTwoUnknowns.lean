import VerifiedTalmud.Catalog
/-! 70b:1–2. Each proposal ends with the same demand for advance knowledge on the thirteenth. Hold other factors fixed. More registrants can remove abundance and a pure majority can defeat the second forecast. With either excuse absent the other must stand on its own. -/
namespace Talmud.TheThirteenthAndTwoUnknowns
open Catalog

def paragraph1 : List String := ["במרובה", "מנא", "ידעי"]
def paragraph2 : List String := ["ואלא", "שבא", "בטומאה", "סוף", "סוף", "מנא", "ידעי"]

def words : List String := paragraph1 ++ paragraph2
abbrev excuse204 (plentiful impure : Bool) := plentiful || impure

theorem textualCase  :
    ((words.drop 0).take 3 = ["במרובה", "מנא", "ידעי"] ∧
     (words.drop 3).take 7 = ["ואלא", "שבא", "בטומאה", "סוף", "סוף", "מנא", "ידעי"]) ∧
    (paragraph1.drop 1 = ["מנא","ידעי"] ∧ paragraph2.drop 5 = paragraph1.drop 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Bool) :
    ((words.drop 0).take 1 = ["במרובה"] ∧
     (words.drop 3).take 3 = ["ואלא", "שבא", "בטומאה"]) ∧
    (excuse204 false x = x ∧ excuse204 x false = x ∧ excuse204 false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TheThirteenthAndTwoUnknowns
