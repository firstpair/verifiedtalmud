import VerifiedTalmud.Catalog
/-! 6a:2–3. Model an ordinary panel by a three-member minimum and consent by an independent route to binding force. In this model only panels smaller than three have their status changed by consent. The discussion contrasts two judges with a single accepted judge. For the accepted single judge, require an error and an undertaking to decide by Torah law for the modeled payment. The judgment can stand and payment still be required exactly when both hold. -/
namespace Talmud.AbahuAndTheAcceptedJudge
open Catalog

def paragraph2 : List String := ["גופא", "א\"ר", "אבהו", "שנים", "שדנו", "דיני", "ממונות", "לדברי", "הכל", "אין", "דיניהם", "דין", "איתיביה", "רבי", "אבא", "לרבי", "אבהו", "דן", "את", "הדין", "וזיכה", "את", "החייב", "וחייב", "את", "הזכאי", "טימא", "את", "הטהור", "טיהר", "את", "הטמא", "מה", "שעשה", "עשוי", "ומשלם", "מביתו"]
def paragraph3 : List String := ["הכא", "במאי", "עסקינן", "דקיבלוהו", "עלייהו", "אי", "הכי", "אמאי", "משלם", "מביתו", "דאמרו", "ליה", "דיינת", "לן", "דין", "תורה"]

def words : List String := paragraph2 ++ paragraph3
def binding (accepted : Bool) (panel : Nat) := accepted || decide (3 ≤ panel)
def pays (accepted error strict : Bool) := accepted && error && strict

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אבהו"]) else
  if p = «rabbi-abba» then decide ((words.drop 13).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 3).take 4 = ["שנים", "שדנו", "דיני", "ממונות"] ∧
     (words.drop 37).take 5 = ["הכא", "במאי", "עסקינן", "דקיבלוהו", "עלייהו"]) ∧
    (binding true n ≠ binding false n ↔ n < 3) := by
  refine ⟨by decide, ?_⟩
  simp [binding]

theorem consequence (a e s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 32).take 5 = ["מה", "שעשה", "עשוי", "ומשלם", "מביתו"] ∧
     (words.drop 47).take 6 = ["דאמרו", "ליה", "דיינת", "לן", "דין", "תורה"]) ∧
    ((binding a 1 = true ∧ pays a e s = true) ↔ a = true ∧ e = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> cases s <;> decide

end Talmud.AbahuAndTheAcceptedJudge
