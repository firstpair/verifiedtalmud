import VerifiedTalmud.Catalog
/-! 27b:2–3. The two requirements in this baraita are proper intent and alignment. The test holds other conditions fixed. The inner rites and the purification case retain the intent requirement. A difference arises only for proper intent without alignment. -/
namespace Talmud.TwoDefectsAndThreeSprinklingContexts
open Catalog

def paragraph2 : List String := ["ת\"ר", "שבע", "הזאות", "שבפרה", "שעשאן", "בין", "שלא", "לשמן", "בין", "שלא", "מכוונות", "(אל", "נכח", "פני", "אוהל", "מועד)", "פסולות"]
def paragraph3 : List String := ["ושבפנים", "ושבמצורע", "שלא", "לשמן", "פסולות", "שלא", "מכוונות", "כשרות"]

def words : List String := paragraph2 ++ paragraph3
abbrev accepted122 (heifer proper aligned : Bool) := proper && (!heifer || aligned)

theorem textualCase (p a : Bool) :
    ((words.drop 1).take 3 = ["שבע", "הזאות", "שבפרה"] ∧
     (words.drop 5).take 6 = ["בין", "שלא", "לשמן", "בין", "שלא", "מכוונות"] ∧
     (words.drop 16).take 1 = ["פסולות"]) ∧
    (accepted122 true p a = false ↔ p = false ∨ a = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (p a : Bool) :
    ((words.drop 17).take 8 = ["ושבפנים", "ושבמצורע", "שלא", "לשמן", "פסולות", "שלא", "מכוונות", "כשרות"]) ∧
    (accepted122 false p a ≠ accepted122 true p a ↔ p = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.TwoDefectsAndThreeSprinklingContexts
