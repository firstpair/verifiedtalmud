import VerifiedTalmud.Catalog
/-! 59a:2–3. The numbers are the reduced and the extended measurement in cubits and the excess of the diagonal over the straight measure. The mishna follows the one who extended it; the figures are illustrative, a 2000-cubit limit whose diagonal adds about 800. Abaye accepts the extension only if it does not exceed the difference made by measuring along the diagonal; beyond that the limit is measured again and the shorter figure stands meanwhile. -/
namespace Talmud.SurveyorExtendsWithinTheDiagonal
open Catalog

def paragraph2 : List String := ["ריבה", "לאחד", "ומיעט", "לאחד", "כו':", "הא", "תו", "למה", "לי", "היינו", "הך", "הכי", "קאמר", "ריבה", "אחד", "ומיעט", "אחד", "שומעין", "לזה", "שריבה"]
def paragraph3 : List String := ["אמר", "אביי", "ובלבד", "שלא", "ירבה", "יותר", "ממדת", "העיר", "באלכסונא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev acceptedLimit (shorter longer diagonalExcess : Nat) : Nat := if longer - shorter ≤ diagonalExcess then longer else shorter

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 20).take 3 = ["אמר", "אביי", "ובלבד"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 3 = ["שומעין", "לזה", "שריבה"]) ∧
    (acceptedLimit 2000 2400 800 = 2400) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 22).take 7 = ["ובלבד", "שלא", "ירבה", "יותר", "ממדת", "העיר", "באלכסונא:"]) ∧
    (acceptedLimit 2000 2900 800 = 2000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SurveyorExtendsWithinTheDiagonal
