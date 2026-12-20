import VerifiedTalmud.Catalog
/-! 89b:21. Hold all three pieces of evidence fixed. For distinct dates the later contract supports a second marriage obligation. Same-date documents are outside the comparison. The continuation uses the order of the two written dates. Under either strict order, shifting both by any interval preserves the number. -/
namespace Talmud.ThreePiecesOfMaritalEvidence
open Catalog

def words : List String := ["ת\"ר", "הוציאה", "גט", "וכתובה", "ומיתה"]
def context90ap1 : List String := ["אם", "גט", "קודם", "לכתובה", "גובה", "שתי", "כתובות", "כתובה", "קודמת", "לגט", "אינה", "גובה", "אלא", "כתובה", "אחת", "שהמגרש", "את", "אשתו", "והחזירה", "על", "מנת", "כתובה", "הראשונה", "החזירה:"]


def claims (bill contract : Nat) := if bill < contract then 2 else 1

theorem laterWriting (g k : Nat) :
    ((context90ap1.drop 0).take 7 = ["אם", "גט", "קודם", "לכתובה", "גובה", "שתי", "כתובות"] ∧
     (words.drop 1).take 4 = ["הוציאה", "גט", "וכתובה", "ומיתה"]) ∧
    (g ≠ k → (claims g k = 2 ↔ g < k)) := by
  refine ⟨by decide, ?_⟩
  by_cases h : g < k <;> simp [claims, h]

theorem orderOnly (g k n : Nat) :
    ((context90ap1.drop 0).take 7 = ["אם", "גט", "קודם", "לכתובה", "גובה", "שתי", "כתובות"] ∧
     (context90ap1.drop 7).take 8 = ["כתובה", "קודמת", "לגט", "אינה", "גובה", "אלא", "כתובה", "אחת"] ∧
     (words.drop 2).take 3 = ["גט", "וכתובה", "ומיתה"]) ∧
    (g ≠ k → claims (g+n) (k+n) = claims g k) := by
  refine ⟨by decide, ?_⟩
  simp [claims]

end Talmud.ThreePiecesOfMaritalEvidence
