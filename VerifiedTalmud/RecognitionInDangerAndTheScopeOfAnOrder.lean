import VerifiedTalmud.Catalog
/-! 66a:10–11. For the case of the voice in the pit hold the request for delivery fixed. Compare the recognition requirement with the emergency exception. Use the mishna’s ordinary case. The instruction to write alone leaves the delivery condition unsatisfied. -/
namespace Talmud.RecognitionInDangerAndTheScopeOfAnOrder
open Catalog

def paragraph10 : List String := ["ודלמא", "צרה", "היא", "תנא", "דבי", "רבי", "ישמעאל", "בשעת", "הסכנה", "כותבין", "ונותנין", "אע\"פ", "שאין", "מכירין:"]
def paragraph11 : List String := ["מתני׳", "הבריא", "שאמר", "כתבו", "גט", "לאשתי", "רצה", "לשחק", "בה"]

def words : List String := paragraph10 ++ paragraph11
abbrev passesRecognition (danger known : Bool) := danger || known
abbrev delivery (danger known instructed : Bool) := passesRecognition danger known && instructed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 11 = ["תנא", "דבי", "רבי", "ישמעאל", "בשעת", "הסכנה", "כותבין", "ונותנין", "אע\"פ", "שאין", "מכירין:"]) ∧
    (delivery true k true ≠ delivery false k true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 8 = ["הבריא", "שאמר", "כתבו", "גט", "לאשתי", "רצה", "לשחק", "בה"]) ∧
    (delivery false k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.RecognitionInDangerAndTheScopeOfAnOrder
