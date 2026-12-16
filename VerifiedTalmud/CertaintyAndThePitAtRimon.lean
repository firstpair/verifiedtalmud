import VerifiedTalmud.Catalog
/-! 42a:1–6. The objection assumes certain initial impurity and uncertain removal. The first reply questions whether the object was a body at all. This answer treats removal by the animals as certain. Neither account requires uncertainty to overturn certainty. -/
namespace Talmud.CertaintyAndThePitAtRimon
open Catalog

def paragraph1 : List String := ["של", "מציק", "אחד", "ברימון", "שהטילה", "נפל", "לבור", "ובא", "כהן", "והציץ", "לידע", "אם", "זכר", "אם", "נקבה", "ובא", "מעשה", "לפני", "חכמים", "וטיהרוהו", "מפני", "שחולדה", "וברדלס", "מצוין", "שם"]
def paragraph2 : List String := ["והא", "הכא", "דודאי", "הטילה", "נפל", "ספק", "גררוהו", "ספק", "לא", "גררוהו", "וקאתי", "ספק", "ומוציא", "מידי", "ודאי"]
def paragraph3 : List String := ["לא", "תימא", "הטילה", "נפל", "לבור", "אלא", "אימא", "הטילה", "כמין", "נפל", "לבור"]
def paragraph4 : List String := ["והא", "לידע", "אם", "זכר", "אם", "נקבה", "הוא", "קתני"]
def paragraph5 : List String := ["ה\"ק", "לידע", "אם", "רוח", "הפילה", "אם", "נפל", "הטילה", "ואת\"ל", "נפל", "הטילה", "לידע", "אם", "זכר", "אם", "נקבה"]
def paragraph6 : List String := ["ואיבעית", "אימא", "כיון", "שחולדה", "וברדלס", "מצוין", "שם", "ודאי", "גררוהו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev counterexample272 (certainBody certainRemoval : Bool) := certainBody && !certainRemoval

theorem textualCase  :
    ((words.drop 19).take 6 = ["וטיהרוהו", "מפני", "שחולדה", "וברדלס", "מצוין", "שם"] ∧
     (words.drop 27).take 8 = ["דודאי", "הטילה", "נפל", "ספק", "גררוהו", "ספק", "לא", "גררוהו"] ∧
     (words.drop 45).take 6 = ["אלא", "אימא", "הטילה", "כמין", "נפל", "לבור"]) ∧
    (counterexample272 true false = true ∧ counterexample272 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 75).take 9 = ["ואיבעית", "אימא", "כיון", "שחולדה", "וברדלס", "מצוין", "שם", "ודאי", "גררוהו"]) ∧
    (counterexample272 b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CertaintyAndThePitAtRimon
