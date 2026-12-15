import VerifiedTalmud.Catalog
/-! 7b:1–2. Rava reads the case as a third party finding a ratified note. The concern about subsequent payment remains. List the concern highlighted in each case. Assume the finder has no further evidence. -/
namespace Talmud.RavasInterpretationOfTheRatifiedNote
open Catalog

def paragraph1 : List String := ["מאי", "שנא", "ליד", "דיין", "אמר", "רבא", "הכי", "קאמר", "ואחר", "שמצא", "שטר", "שנפל", "ליד", "דיין", "והיכי", "דמי", "דכתב", "ביה", "הנפק", "לא", "יוציאו", "עולמית"]
def paragraph2 : List String := ["ולא", "מיבעיא", "לא", "כתב", "ביה", "הנפק", "דאיכא", "למימר", "כתב", "ללות", "ולא", "לוה", "אלא", "אפי'", "כתב", "ביה", "הנפק", "דמקוים", "לא", "יחזיר", "דחיישינן", "לפירעון"]

def words : List String := paragraph1 ++ paragraph2
abbrev reader := «rava»
abbrev concern (ratified : Bool) := if ratified then "repaid" else "never borrowed"
abbrev blocked (ratified : Bool) := concern ratified ∈ ["repaid","never borrowed"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 4).take 2 = ["אמר", "רבא"] ∧
     (words.drop 8).take 6 = ["ואחר", "שמצא", "שטר", "שנפל", "ליד", "דיין"] ∧
     (words.drop 16).take 3 = ["דכתב", "ביה", "הנפק"]) ∧
    (reader = «rava» ∧ concern true = "repaid") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 4 = ["כתב", "ללות", "ולא", "לוה"] ∧
     (words.drop 39).take 5 = ["דמקוים", "לא", "יחזיר", "דחיישינן", "לפירעון"]) ∧
    (blocked r ∧ concern r ≠ concern (!r)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavasInterpretationOfTheRatifiedNote
