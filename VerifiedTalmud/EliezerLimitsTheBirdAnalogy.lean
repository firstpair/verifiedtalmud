import VerifiedTalmud.Catalog
/-! 27b:6. Compare only the minimum counts in the two categories under the proposed analogy. Model the two available simanim. Excluding sufficiency of one for an animal leaves a requirement of both, while the bird retains its threshold. -/
namespace Talmud.EliezerLimitsTheBirdAnalogy
open Catalog

def words : List String := ["ור'", "אליעזר", "האי", "זאת", "מאי", "עביד", "ליה", "אי", "לאו", "זאת", "הוה", "אמינא", "מה", "עוף", "בסימן", "אחד", "אף", "בהמה", "בסימן", "אחד", "כתב", "רחמנא", "זאת"]

abbrev required (restricted bird : Bool) := if restricted && !bird then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 8 = ["מה", "עוף", "בסימן", "אחד", "אף", "בהמה", "בסימן", "אחד"]) ∧
    (required false b = required false (!b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 3 = ["אי", "לאו", "זאת"] ∧
     (words.drop 20).take 3 = ["כתב", "רחמנא", "זאת"]) ∧
    ((required true b ≠ required false b) ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.EliezerLimitsTheBirdAnalogy
