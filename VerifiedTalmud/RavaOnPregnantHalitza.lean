import VerifiedTalmud.Catalog
/-! 35b:24. The flags mark that intercourse is valid and that ḥalitza is valid. Whichever way, both have the same status; Rava argues they cannot be separated. Rava. -/
namespace Talmud.RavaOnPregnantHalitza
open Catalog

def words : List String := ["אמר", "ליה", "רבא", "מה", "נפשך", "אי", "ביאת", "מעוברת", "שמה", "ביאה", "חליצת", "מעוברת", "שמה", "חליצה", "ואי", "ביאת", "מעוברת", "לא", "שמה", "ביאה", "חליצת", "מעוברת", "נמי", "לא", "שמה", "חליצה", "דהא", "קי\"ל"]

abbrev halitzaValid (intercourseValid : Bool) : Bool := intercourseValid
abbrev sameStatus (intercourseValid halitza : Bool) : Bool := intercourseValid == halitza

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 11 = ["מה", "נפשך", "אי", "ביאת", "מעוברת", "שמה", "ביאה", "חליצת", "מעוברת", "שמה", "חליצה"]) ∧
    (sameStatus i (halitzaValid i) = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אמר", "ליה", "רבא"]) ∧
    (sameStatus true false = false ∧ sameStatus false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaOnPregnantHalitza
