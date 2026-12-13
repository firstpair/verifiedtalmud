import VerifiedTalmud.Catalog
/-! 37a:12. In Rava’s reading, the two approaches to uncertainty lead to opposite rulings for the second child alone. The proposed marriage here is to a woman whose status is definite. In the two cases modeled, someone denied permission could still have either of two standings. Once the first child’s eligibility is excluded, the ruling must reflect the second child’s doubtful standing under Rabbi Eliezer ben Yaakov’s view. -/
namespace Talmud.RavaUncertainLineage
open Catalog

def words : List String := ["רבא", "אמר", "הכי", "קאמר", "ראשון", "ראוי", "להיות", "כהן", "גדול", "ושני", "ממזר", "ודאי", "מספק", "ומותר", "בממזרת", "ורבי", "אליעזר", "בן", "יעקב", "אומר", "אין", "ודאי", "ממזר", "מספק", "אלא", "ספק", "ממזר", "ואסור", "בממזרת"]

inductive Standing where
  | eligible | doubtful | definite
deriving DecidableEq
def status (second strictEvidence : Bool) : Standing :=
  if second then (if strictEvidence then .doubtful else .definite) else .eligible
def mayMarry (s : Standing) := decide (s = .definite)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (second : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["ושני", "ממזר", "ודאי", "מספק", "ומותר", "בממזרת"] ∧
     (words.drop 24).take 5 = ["אלא", "ספק", "ממזר", "ואסור", "בממזרת"]) ∧
    (mayMarry (status second false) ≠ mayMarry (status second true) ↔ second = true) := by
  refine ⟨by decide, ?_⟩
  cases second <;> decide

theorem consequence (s e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["ראשון", "ראוי", "להיות", "כהן", "גדול"] ∧
     (words.drop 15).take 9 = ["ורבי", "אליעזר", "בן", "יעקב", "אומר", "אין", "ודאי", "ממזר", "מספק"]) ∧
    ((mayMarry (status s e) = false ∧ status s e ≠ .eligible) ↔ s = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.RavaUncertainLineage
