import VerifiedTalmud.Catalog
/-! 10b:6. Count Samaritan witnesses; the flag says whether it is a bill of divorce. Not even one. -/
namespace Talmud.OneSamaritanWitness
open Catalog

def words : List String := ["אי", "ממתניתין", "הוה", "אמינא", "אפי'", "תרי", "נמי", "והאי", "דקתני", "חד", "משום", "דבשטרות", "אפי'", "חד", "נמי", "לא", "קמ\"ל"]

abbrev valid2672 (witnesses : Nat) (divorce : Bool) : Bool := divorce && witnesses ≥ 1

theorem textualCase  :
    ((words.drop 0).take 7 = ["אי", "ממתניתין", "הוה", "אמינא", "אפי'", "תרי", "נמי"]) ∧
    (valid2672 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["משום", "דבשטרות", "אפי'", "חד", "נמי", "לא"]) ∧
    (valid2672 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneSamaritanWitness
