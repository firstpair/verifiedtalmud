import VerifiedTalmud.Catalog
/-! 99a:16–17. The flags mark being before one’s teacher and spitting the phlegm out. “All who hate Me love death” is read “who make Me hated”. He is culpable only for coughing and also spitting it out; coughing alone does not count. -/
namespace Talmud.PhlegmBeforeOnesTeacher
open Catalog

def paragraph16 : List String := ["אמר", "ר\"ל", "כיח", "בפני", "רבו", "חייב", "מיתה", "שנאמר", "(משלי", "ח,", "לו)", "כל", "משנאי", "אהבו", "מות", "אל", "תקרי", "למשנאי", "אלא", "למשניאי"]
def paragraph17 : List String := ["והא", "מינס", "אניס", "כיח", "ורק", "קאמרינן:"]

def words : List String := paragraph16 ++ paragraph17
abbrev culpable (beforeTeacher spitsOut : Bool) : Bool := beforeTeacher && spitsOut

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["אמר", "ר\"ל"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 5 = ["כיח", "בפני", "רבו", "חייב", "מיתה"]) ∧
    (culpable t s = true ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 21).take 4 = ["מינס", "אניס", "כיח", "ורק"]) ∧
    (culpable t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PhlegmBeforeOnesTeacher
