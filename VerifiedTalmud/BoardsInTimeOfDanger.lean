import VerifiedTalmud.Catalog
/-! 14b:9. Rabbi Yehuda (bar Il’ai) tells that in a time of danger they roofed a porch with boards four handbreadths wide. The Sages answer that what was done in a time of danger proves nothing. The flags mark an emergency and the practice. -/
namespace Talmud.BoardsInTimeOfDanger
open Catalog

def words : List String := ["א\"ר", "יהודה", "מעשה", "בשעת", "הסכנה", "שהביאנו", "נסרים", "שהיו", "בהן", "ארבעה", "וסיככנו", "על", "גבי", "מרפסת", "וישבנו", "תחתיהן", "אמרו", "לו", "משם", "ראיה", "אין", "שעת", "הסכנה", "ראיה"]

abbrev atLeastFour (w : Nat) : Prop := 4 ≤ w
abbrev proofFromPractice (emergency practice : Bool) := practice && !emergency

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["א\"ר", "יהודה", "מעשה"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["שהביאנו", "נסרים", "שהיו", "בהן", "ארבעה"]) ∧
    (atLeastFour 4 ∧ (atLeastFour w ↔ 3 < w)) := by
  refine ⟨by decide, ?_⟩
  unfold atLeastFour
  omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 4 = ["אין", "שעת", "הסכנה", "ראיה"]) ∧
    (proofFromPractice true p = false ∧ proofFromPractice false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BoardsInTimeOfDanger
