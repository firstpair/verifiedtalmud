import VerifiedTalmud.Catalog
/-! 18a:3. Read the first rule as entry near the expected onset and the second as withdrawal. Knowing a rule allows a factual mistake about timing. Test both uniform ignorance and uniform expertise. -/
namespace Talmud.RavasTwoKindsOfAwareness
open Catalog

def words : List String := ["הדר", "אמר", "רבא", "לעולם", "בסמוך", "לוסתה", "ובתלמיד", "חכם", "ותלמיד", "חכם", "לזו", "ואין", "תלמיד", "חכם", "לזו"]

abbrev revisedCase (near knowsEntry knowsExit : Bool) := near && knowsEntry && !knowsExit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (n a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["הדר", "אמר", "רבא", "לעולם", "בסמוך", "לוסתה"] ∧
     (words.drop 8).take 7 = ["ותלמיד", "חכם", "לזו", "ואין", "תלמיד", "חכם", "לזו"]) ∧
    (revisedCase n a b = true ↔ n = true ∧ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases a <;> cases b <;> decide

theorem consequence (n k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["ותלמיד", "חכם", "לזו", "ואין", "תלמיד", "חכם", "לזו"]) ∧
    (revisedCase n k k = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases k <;> decide

end Talmud.RavasTwoKindsOfAwareness
