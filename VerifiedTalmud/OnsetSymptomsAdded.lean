import VerifiedTalmud.Catalog
/-! 63b:2. Count the heavy head, heavy limbs, trembling and belching once each. The paragraph attributes the addition to Rabba bar Ulla, whose catalog identity is not settled here. A hypothetical doubling of the four listed symptoms. -/
namespace Talmud.OnsetSymptomsAdded
open Catalog

def words : List String := ["וכמין", "צמרמורות", "וכו'", "וכן", "כיוצא", "בהן", "לאתויי", "מאי", "אמר", "רבה", "בר", "עולא", "לאתויי", "אשה", "שראשה", "כבד", "עליה", "ואבריה", "כבדים", "עליה", "ורותתת", "וגוסה"]

theorem textualCase (a b c d : Nat) :
    ((words.drop 13).take 9 = ["אשה", "שראשה", "כבד", "עליה", "ואבריה", "כבדים", "עליה", "ורותתת", "וגוסה"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    ((words.drop 3).take 5 = ["וכן", "כיוצא", "בהן", "לאתויי", "מאי"]) ∧
    (n = 4 → 2*n - n = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OnsetSymptomsAdded
