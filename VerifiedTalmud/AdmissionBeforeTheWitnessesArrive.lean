import VerifiedTalmud.Catalog
/-! 14b:20–23. The proposed reading of the witness clause entails exemption for an admission followed by testimony. The opposing position holds the person liable in that sequence. When the phrase serves as an introduction, this particular exclusion no longer follows from it. -/
namespace Talmud.AdmissionBeforeTheWitnessesArrive
open Catalog

def paragraph20 : List String := ["על", "פי", "עדים:"]
def paragraph21 : List String := ["פרט", "למודה", "בקנס", "ואחר", "כך", "באו", "עדים", "שהוא", "פטור"]
def paragraph22 : List String := ["הניחא", "למאן", "דאמר", "מודה", "בקנס", "ואחר", "כך", "באו", "עדים", "פטור", "אלא", "למאן", "דאמר", "מודה", "בקנס", "ואחר", "כך", "באו", "עדים", "חייב", "מאי", "איכא", "למימר"]
def paragraph23 : List String := ["סיפא", "אצטריך", "ליה"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23
abbrev reads112 (exempts excludes : Bool) := !excludes || exempts

theorem textualCase (e : Bool) :
    ((words.drop 0).take 3 = ["על", "פי", "עדים:"] ∧
     (words.drop 3).take 9 = ["פרט", "למודה", "בקנס", "ואחר", "כך", "באו", "עדים", "שהוא", "פטור"] ∧
     (words.drop 25).take 7 = ["מודה", "בקנס", "ואחר", "כך", "באו", "עדים", "חייב"]) ∧
    (reads112 e true = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 22).take 10 = ["אלא", "למאן", "דאמר", "מודה", "בקנס", "ואחר", "כך", "באו", "עדים", "חייב"] ∧
     (words.drop 35).take 3 = ["סיפא", "אצטריך", "ליה"]) ∧
    (reads112 e false = true ∧ reads112 (!e) false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AdmissionBeforeTheWitnessesArrive
