import VerifiedTalmud.Catalog
/-! 26a:1–2. Under the passage’s classification the preceding sandal counts as a birth but supplies no prior heir. The coordinates track inheritance and redemption. Holding all other qualifications fixed, the split requires an earlier birth without a qualifying heir. -/
namespace Talmud.TheTwinFollowingTheSandal
open Catalog

def paragraph1 : List String := ["גבי", "בכורות", "למאי", "הלכתא"]
def paragraph2 : List String := ["לבא", "אחריו", "בכור", "לנחלה", "ואין", "בכור", "לכהן"]

def words : List String := paragraph1 ++ paragraph2
abbrev first148 (priorHeir priorBirth : Bool) := (!priorHeir,!priorBirth)

theorem textualCase  :
    ((words.drop 0).take 4 = ["גבי", "בכורות", "למאי", "הלכתא"] ∧
     (words.drop 4).take 4 = ["לבא", "אחריו", "בכור", "לנחלה"]) ∧
    (first148 false true = (true,false) ∧ first148 false false = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h b : Bool) :
    ((words.drop 6).take 5 = ["בכור", "לנחלה", "ואין", "בכור", "לכהן"]) ∧
    (first148 h b = (true,false) ↔ h = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.TheTwinFollowingTheSandal
