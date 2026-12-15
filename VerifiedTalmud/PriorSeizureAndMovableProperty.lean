import VerifiedTalmud.Catalog
/-! 14b:7–8. Restrict the classification to land and movable property under the quoted rule. The closing question asks for the derivation. The distinction here is the baraita’s own, with no resolution of the derivation assumed. -/
namespace Talmud.PriorSeizureAndMovableProperty
open Catalog

def paragraph7 : List String := ["דתנו", "רבנן", "שוה", "כסף", "מלמד", "שאין", "בית", "דין", "נזקקין", "אלא", "לנכסים", "שיש", "להן", "אחריות", "אבל", "אם", "קדם", "ניזק", "ותפס", "מטלטלין", "בית", "דין", "גובין", "לו", "מהן"]
def paragraph8 : List String := ["אמר", "מר", "שוה", "כסף", "מלמד", "שאין", "בית", "דין", "נזקקין", "אלא", "לנכסים", "שיש", "להן", "אחריות", "מאי", "משמע"]

def words : List String := paragraph7 ++ paragraph8
abbrev collect (land prior : Bool) := land || prior

theorem textualCase (l : Bool) :
    ((words.drop 2).take 12 = ["שוה", "כסף", "מלמד", "שאין", "בית", "דין", "נזקקין", "אלא", "לנכסים", "שיש", "להן", "אחריות"]) ∧
    (collect l false = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 14).take 11 = ["אבל", "אם", "קדם", "ניזק", "ותפס", "מטלטלין", "בית", "דין", "גובין", "לו", "מהן"] ∧
     (words.drop 39).take 2 = ["מאי", "משמע"]) ∧
    (collect l true ≠ collect l false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PriorSeizureAndMovableProperty
