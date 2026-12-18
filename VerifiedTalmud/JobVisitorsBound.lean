import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 16b:4. Job’s three friends arrive together from places pairwise three hundred parasangs apart.
MODEL: Assume each pair of journeys via the common gate is at least the direct distance. No speed, route or starting time is asserted.
-/
namespace Talmud.JobVisitorsBound
open Catalog

def test (v : Person) (other : Person) (left right : Nat) := ((v=«sophar-the-naamite» ∧ other=«eliphaz-(friend-of-job)») ∨ (v=«eliphaz-(friend-of-job)» ∧ other=«bildad») ∨ (v=«bildad» ∧ other=«sophar-the-naamite»)) ∧ 300≤left+right

def attribution4 : List String := ["(איוב", "ב,", "יא)", "וישמעו", "שלשת", "רעי", "איוב", "את", "כל", "הרעה", "הזאת", "הבאה", "עליו", "ויבאו", "איש", "ממקומו", "אליפז", "התימני", "ובלדד", "השוחי", "וצופר", "הנעמתי", "ויועדו", "יחדו", "לבוא", "לנוד", "לו", "ולנחמו", "מאי", "ויועדו", "יחדו", "אמר", "רב", "יהודה", "אמר", "רב", "מלמד", "שנכנסו", "כולן", "בשער", "אחד", "ותנא", "בין", "כל", "אחד", "ואחד", "שלש", "מאות", "פרסי"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 32).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution4.drop 34).take 3 = ["אמר", "רב", "מלמד"]) else
  if p = «job-of-uz» then decide ((attribution4.drop 5).take 2 = ["רעי", "איוב"]) else
  if p = «book-of-job» then decide ((attribution4.drop 0).take 1 = ["(איוב"]) else
  false

theorem criterion (z e b : Nat) (h : test «sophar-the-naamite» «eliphaz-(friend-of-job)» z e) (k : test «eliphaz-(friend-of-job)» «bildad» e b) (m : test «bildad» «sophar-the-naamite» b z) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «job-of-uz» = true ∧
     participant «book-of-job» = true) ∧
    (450≤z+e+b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«sophar-the-naamite»,«eliphaz-(friend-of-job)»,«bildad»] at * <;> grind

theorem boundary (z e b : Nat) (h : test «sophar-the-naamite» «eliphaz-(friend-of-job)» z e) (k : test «eliphaz-(friend-of-job)» «bildad» e b) (m : test «bildad» «sophar-the-naamite» b z) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «job-of-uz» = true ∧
     participant «book-of-job» = true) ∧
    (z+e+b=450 ↔ z=150 ∧ e=150 ∧ b=150) := by
  refine ⟨by decide, ?_⟩
  simp [test,«sophar-the-naamite»,«eliphaz-(friend-of-job)»,«bildad»] at * <;> grind

end Talmud.JobVisitorsBound
