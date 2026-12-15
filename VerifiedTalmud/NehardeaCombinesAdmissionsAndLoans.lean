import VerifiedTalmud.Catalog
/-! 30b:22–23. He had heard that they knock down palm trees and set them up again: they build an explanation and then undo it. The flags mark the undoing and Meḥoza. The Sages of Neharde’a combine testimonies of admissions and loans in any order, following Rabbi Yehoshua ben Korḥa, who does not require the witnesses to have seen together. The flag marks testimony from the same time. -/
namespace Talmud.NehardeaCombinesAdmissionsAndLoans
open Catalog

def paragraph22 : List String := ["אמר", "ליה", "היינו", "דשמיע", "לי", "עלייכו", "דרמיתו", "דיקלי", "וזקפיתו", "להו"]
def paragraph23 : List String := ["נהרדעי", "אמרי", "בין", "הודאה", "אחר", "הודאה", "בין", "הודאה", "אחר", "הלואה", "בין", "הלואה", "אחר", "הלואה", "בין", "הלואה", "אחר", "הודאה", "מצטרפות", "כמאן", "כר'", "יהושע", "בן", "קרחה"]

def words : List String := paragraph22 ++ paragraph23
abbrev combine (p : Person) (sameTime : Bool) : Bool := if p = «rabbi-yehoshua-b-korha» then true else sameTime
abbrev knocksDown (builtThenUndid : Bool) (mehoza : Bool) : Bool := builtThenUndid && mehoza

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 30).take 4 = ["כר'", "יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 2).take 8 = ["היינו", "דשמיע", "לי", "עלייכו", "דרמיתו", "דיקלי", "וזקפיתו", "להו"]) ∧
    (knocksDown true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 20).take 14 = ["בין", "הלואה", "אחר", "הלואה", "בין", "הלואה", "אחר", "הודאה", "מצטרפות", "כמאן", "כר'", "יהושע", "בן", "קרחה"]) ∧
    (combine «rabbi-yehoshua-b-korha» s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NehardeaCombinesAdmissionsAndLoans
