import VerifiedTalmud.Catalog
/-! 16a:1–4. Start with a possibility. Distinguish the later confirmation needed to proceed from a fact assumed at the outset. Apply the alternative account’s certainty assumption only to the reported setting. -/
namespace Talmud.NestedQuestionsInThePit
open Catalog

def paragraph1 : List String := ["כמין", "נפל"]
def paragraph2 : List String := ["והא", "לידע", "אם", "זכר", "אם", "נקבה", "קתני"]
def paragraph3 : List String := ["ה\"ק", "ובא", "כהן", "והציץ", "בו", "לידע", "אם", "נפל", "הפילה", "אם", "רוח", "הפילה", "ואת\"ל", "נפל", "הפילה", "לידע", "אם", "זכר", "אם", "נקבה"]
def paragraph4 : List String := ["ואיבעית", "אימא", "כיון", "דחולדה", "וברדלס", "מצויים", "שם", "ודאי", "גררוהו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev secondQuestion (possible confirmed : Bool) := possible && confirmed
abbrev remains (present removed : Bool) := present && !removed

theorem textualCase (c : Bool) :
    ((words.drop 14).take 7 = ["לידע", "אם", "נפל", "הפילה", "אם", "רוח", "הפילה"] ∧
     (words.drop 21).take 8 = ["ואת\"ל", "נפל", "הפילה", "לידע", "אם", "זכר", "אם", "נקבה"]) ∧
    (secondQuestion true c = c ∧ secondQuestion false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    ((words.drop 31).take 7 = ["כיון", "דחולדה", "וברדלס", "מצויים", "שם", "ודאי", "גררוהו"]) ∧
    (remains p true = false ∧ remains p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NestedQuestionsInThePit
