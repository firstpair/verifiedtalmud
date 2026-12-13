import VerifiedTalmud.Catalog
/-! 7a:6. Rav Yehuda reports Rav’s restriction on the kind of people counted. If a numerical cutoff alone excludes even ten, it must also exclude every smaller group. This tests the proposed count-only explanation. If a qualified group no larger than ten is admitted while the cited group of ten is rejected, no upward-closed size threshold can reproduce both decisions. -/
namespace Talmud.RavAndTheCounterexampleOfTen
open Catalog

def words : List String := ["תלמידי", "חכמים", "אין", "כולי", "עלמא", "לא", "לימא", "מסייע", "ליה", "לאידך", "דרב", "דאמר", "רב", "יהודה", "אמר", "רב", "לא", "שנו", "אלא", "כשרין", "אבל", "פרוצין", "אפילו", "עשרה", "נמי", "לא", "מעשה", "היה", "והוציאוה", "עשרה", "במטה"]

def enough (n cutoff : Nat) := cutoff ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 14).take 3 = ["אמר", "רב", "לא"]) else
  false

theorem textualCase (k n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["תלמידי", "חכמים", "אין", "כולי", "עלמא", "לא"] ∧
     (words.drop 19).take 7 = ["כשרין", "אבל", "פרוצין", "אפילו", "עשרה", "נמי", "לא"]) ∧
    (¬ enough 10 k → n ≤ 10 → ¬ enough n k) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 4 = ["אפילו", "עשרה", "נמי", "לא"] ∧
     (words.drop 26).take 5 = ["מעשה", "היה", "והוציאוה", "עשרה", "במטה"]) ∧
    (n ≤ 10 → ¬ ∃ k, enough n k ∧ ¬ enough 10 k) := by
  refine ⟨by decide, ?_⟩
  unfold enough; rintro h ⟨k,x,y⟩; omega

end Talmud.RavAndTheCounterexampleOfTen
