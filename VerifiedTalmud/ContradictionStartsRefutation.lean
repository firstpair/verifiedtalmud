import VerifiedTalmud.Catalog
/-! 73b:13–15. The flags mark Rava’s principle that contradiction begins refutation, and that the witnesses were contradicted before they were refuted. On his principle they pay even so. The same flags. On Abaye’s reading the later witnesses reversed and refuted at once, so the intermediate witnesses were not contradicted first and pay without Rava’s principle. -/
namespace Talmud.ContradictionStartsRefutation
open Catalog

def paragraph13 : List String := ["וקתני", "ונמצאו", "זוממין", "מציעאי", "משלמין", "דמי", "עין", "לעבד"]
def paragraph14 : List String := ["שמע", "מינה", "הכחשה", "תחילת", "הזמה", "היא"]
def paragraph15 : List String := ["אמר", "אביי", "לא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev payAsConspirators (contradictionStarts contradictedFirst : Bool) : Bool := contradictionStarts || !contradictedFirst

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 3 = ["אמר", "אביי", "לא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 6 = ["שמע", "מינה", "הכחשה", "תחילת", "הזמה", "היא"]) ∧
    (payAsConspirators true c = true ∧ payAsConspirators false true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 14).take 3 = ["אמר", "אביי", "לא"]) ∧
    (payAsConspirators false false = true ∧ (payAsConspirators p c = false → p = false ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.ContradictionStartsRefutation
