import VerifiedTalmud.Catalog
/-! 65a:6. A child who throws away a pebble and takes a nut acquires for himself but not for others. The three stages are numbered here from zero. A minor girl at the matching stage can be betrothed so that she may later refuse. The flag marks keeping the nut, as such a child understands value. -/
namespace Talmud.RavaThreeStagesOfAMinor
open Catalog

def words : List String := ["אמר", "רבא", "ג'", "מדות", "בקטן", "צרור", "וזורקו", "אגוז", "ונוטלו", "זוכה", "לעצמו", "ואין", "זוכה", "לאחרים", "וכנגדן", "בקטנה", "מתקדשת", "למיאון"]

abbrev stage (throwsPebble keepsNut : Bool) : Nat := if throwsPebble then 0 else if keepsNut then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["צרור", "וזורקו", "אגוז", "ונוטלו"]) ∧
    (stage true true = 0 ∧ stage false true = 2 ∧ stage false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["וכנגדן", "בקטנה", "מתקדשת", "למיאון"]) ∧
    (stage false k = (if k then 2 else 1)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.RavaThreeStagesOfAMinor
