import VerifiedTalmud.Catalog
/-! 8b:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.WitnessAndObligation
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "כל", "הרוצה", "לראות", "בה", "רואה", "לא", "שנא", "גברי", "ולא", "שנא", "נשי", "ונשים", "חייבות", "לראותה", "שנאמר", "(יחזקאל", "כג,", "מח)", "ונוסרו", "כל", "הנשים", "ולא", "תעשינה", "כזמתכנה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem permission :
    witness «rava» = [2] ∧
    atWords ["כל", "הרוצה", "לראות", "בה", "רואה"] = [3] ∧
    atWords ["גברי", "ולא", "שנא", "נשי"] = [10] := by decide

theorem obligation :
    witness «rava» = [2] ∧
    atWords ["ונשים", "חייבות", "לראותה"] = [14] ∧
    atWords ["שנאמר", "(יחזקאל", "כג,", "מח)"] = [17] := by decide

end Talmud.WitnessAndObligation
