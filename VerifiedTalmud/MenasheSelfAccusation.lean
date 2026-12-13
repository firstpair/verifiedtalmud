import VerifiedTalmud.Catalog
/-! 25b:1–2. In Rav Menashe’s proposed reconciliation for testimony about a woman, self-incrimination alone cannot establish the disqualifying theft. Assume the only ground at issue is this theft. The distinction between the two categories changes the outcome exactly when there is independent proof. -/
namespace Talmud.MenasheSelfAccusation
open Catalog

def paragraph1 : List String := ["גזלן", "דדבריהם", "כשר", "לעדות", "אשה", "גזלן", "דדברי", "תורה", "פסול", "לעדות", "אשה", "נימא", "רב", "מנשה", "דאמר", "כר'", "יהודה"]
def paragraph2 : List String := ["אמר", "לך", "רב", "מנשה", "אנא", "דאמרי", "אפילו", "לרבנן", "וטעמא", "דרבנן", "הכא", "כדרבא", "דאמר", "רבא", "אדם", "קרוב", "אצל", "עצמו", "ואין", "אדם", "משים", "עצמו", "רשע"]

def words : List String := paragraph1 ++ paragraph2
def barred (torah externalProof : Bool) := torah && externalProof
def proposed (torah externalProof selfReport : Bool) := torah && (externalProof || selfReport)

def inPassage (p : Person) : Bool :=
  if p = «rav-menashe» then decide ((words.drop 12).take 2 = ["רב", "מנשה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 1 = ["יהודה"]) else
  if p = «rava» then decide ((words.drop 30).take 1 = ["רבא"]) else
  false

theorem textualCase (t e s : Bool) :
    (inPassage «rav-menashe» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 4 = ["אדם", "קרוב", "אצל", "עצמו"] ∧
     (words.drop 35).take 5 = ["ואין", "אדם", "משים", "עצמו", "רשע"]) ∧
    (proposed t e s ≠ barred t e ↔ t = true ∧ e = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases e <;> cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-menashe» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["גזלן", "דדבריהם", "כשר", "לעדות", "אשה"] ∧
     (words.drop 5).take 6 = ["גזלן", "דדברי", "תורה", "פסול", "לעדות", "אשה"]) ∧
    (barred true e ≠ barred false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MenasheSelfAccusation
