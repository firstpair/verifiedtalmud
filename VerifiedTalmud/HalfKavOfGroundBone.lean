import VerifiedTalmud.Catalog
/-! 53b:1. Measure the aggregate in quarter-kav units and let the second input mark a separate fragment of barley-grain size under the relevant contact conditions. Exclude all other grounds. If even one qualifying piece remains it gives an independent ground. Grinding away that feature leaves aggregate volume decisive even at the lower measure. -/
namespace Talmud.HalfKavOfGroundBone
open Catalog

def words : List String := ["חצי", "קב", "עצמות", "אין", "רובע", "עצמות", "לא", "היכי", "דמי", "אילימא", "דאית", "בהון", "עצמות", "כשעורה", "תיפוק", "ליה", "משום", "עצם", "כשעורה", "אלא", "דאקמח", "אקמוחי."]

def context53ap9 : List String := ["וחצי", "קב", "עצמות:"]
def requiresShaving (quarters : Nat) (fragment : Bool) :=
  fragment || decide (2 ≤ quarters)

theorem textualCase (b : Bool) :
    ((words.drop 0).take 7 = ["חצי", "קב", "עצמות", "אין", "רובע", "עצמות", "לא"]) ∧
    (((context53ap9.drop 0).take 3 = ["וחצי", "קב", "עצמות:"]) ∧ (requiresShaving 2 b ≠ requiresShaving 1 b ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (q : Nat) :
    ((words.drop 14).take 5 = ["תיפוק", "ליה", "משום", "עצם", "כשעורה"] ∧
     (words.drop 19).take 3 = ["אלא", "דאקמח", "אקמוחי."]) ∧
    (((context53ap9.drop 0).take 3 = ["וחצי", "קב", "עצמות:"]) ∧ ((requiresShaving q false ≠ requiresShaving q true) ↔ q < 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [requiresShaving] <;> omega

end Talmud.HalfKavOfGroundBone
