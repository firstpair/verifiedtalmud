import VerifiedTalmud.Catalog
/-! 17b:1–2. Separate already available buriers from people who could respond to a call. A positive response supplies help. Contrast an unrestricted place rule for the unattended with the instruction to move a body from the road. The challenge concerns the intersection of these cases. -/
namespace Talmud.AnAnswerToTheCallForBurial
open Catalog

def paragraph1 : List String := ["דאית", "ליה", "קוברין", "דתניא", "איזהו", "מת", "מצוה", "כל", "שאין", "לו", "קוברין", "קורא", "ואחרים", "עונין", "אותו", "אין", "זה", "מת", "מצוה"]
def paragraph2 : List String := ["ומת", "מצוה", "קנה", "מקומו", "והתניא", "המוציא", "מת", "מוטל", "בסרטיא", "מפניהו", "לימין", "אסרטיא", "או", "לשמאל", "אסרטיא"]

def words : List String := paragraph1 ++ paragraph2
abbrev unattended1956 (available answer : Bool) := !available && !answer

theorem textualCase (a : Bool) :
    ((words.drop 4).take 7 = ["איזהו", "מת", "מצוה", "כל", "שאין", "לו", "קוברין"] ∧
     (words.drop 11).take 8 = ["קורא", "ואחרים", "עונין", "אותו", "אין", "זה", "מת", "מצוה"]) ∧
    (unattended1956 a false ≠ unattended1956 a true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b road : Bool) :
    ((words.drop 19).take 4 = ["ומת", "מצוה", "קנה", "מקומו"] ∧
     (words.drop 24).take 5 = ["המוציא", "מת", "מוטל", "בסרטיא", "מפניהו"]) ∧
    (unattended1956 a b ≠ (unattended1956 a b && !road) ↔ a = false ∧ b = false ∧ road = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases road <;> decide

end Talmud.AnAnswerToTheCallForBurial
