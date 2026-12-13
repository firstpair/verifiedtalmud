import VerifiedTalmud.Catalog
/-! 68b:16–17. Compare retention of days before an interruption with beginning again. The two balances differ precisely when some earlier days were counted and the new sequence alone is short of the target. The cited examples dispute whether retention is possible. The retained count finishes while the restarted count is incomplete exactly when the number still needed after the new sequence is positive but no greater than the earlier credit. -/
namespace Talmud.EliezerAndTheInterruptedCount
open Catalog

def paragraph16 : List String := ["גמ׳", "תניא", "אמר", "לו", "רבי", "אליעזר", "לר'", "יהושע", "לדבריך", "אתה", "מונה", "בסירוגין", "והתורה", "אמרה", "(ויקרא", "טו,", "כח)", "אחר", "תטהר", "אחר", "אחר", "לכולן", "שלא", "תהא", "טומאה", "מפסקת", "ביניהן"]
def paragraph17 : List String := ["אמר", "לו", "רבי", "יהושע", "ואתה", "אי", "אתה", "מודה", "בזב", "שראה", "קרי", "ובנזיר", "שהילך", "סככות", "ופרעות", "שמונה", "בסירוגין", "והתורה", "אמרה", "(במדבר", "ו,", "יב)", "והימים", "הראשונים", "יפלו"]

def words : List String := paragraph16 ++ paragraph17
def remaining (credit : Bool) (prior subsequent target : Nat) := target-(subsequent+if credit then prior else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 29).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (a b n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 4 = ["לדבריך", "אתה", "מונה", "בסירוגין"] ∧
     (words.drop 22).take 5 = ["שלא", "תהא", "טומאה", "מפסקת", "ביניהן"] ∧
     (words.drop 42).take 2 = ["שמונה", "בסירוגין"]) ∧
    (remaining true a b n ≠ remaining false a b n ↔ 0 < a ∧ b < n) := by
  refine ⟨by decide, ?_⟩
  simp [remaining] <;> omega

theorem consequence (a b n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 49).take 3 = ["והימים", "הראשונים", "יפלו"] ∧
     (words.drop 19).take 3 = ["אחר", "אחר", "לכולן"]) ∧
    ((remaining true a b n = 0 ∧ remaining false a b n ≠ 0) ↔ 0 < n-b ∧ n-b ≤ a) := by
  refine ⟨by decide, ?_⟩
  simp [remaining] <;> omega

end Talmud.EliezerAndTheInterruptedCount
