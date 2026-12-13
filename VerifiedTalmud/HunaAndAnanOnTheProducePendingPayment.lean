import VerifiedTalmud.Catalog
/-! 65b:2–3. For produce from the period before the balance is paid, Rav Anan’s deposit with a third party fits just the clause that allows later payment to transfer title retroactively. Only then does the ultimate payment decision change who gets that produce. The reconciliation with Rav Huna requires the interim produce to remain with the seller in both payment scenarios. In the two clauses that is equivalent to no uncertainty about interim ownership. -/
namespace Talmud.HunaAndAnanOnTheProducePendingPayment
open Catalog

def paragraph2 : List String := ["מתני'", "מכר", "לו", "את", "השדה", "ונתן", "לו", "מקצת", "דמים", "ואמר", "לו", "אימתי", "שתרצה", "הבא", "מעות", "וטול", "את", "שלך", "אסור", "הלוהו", "על", "שדהו", "ואמר", "לו", "אם", "אי", "אתה", "נותן", "לי", "מכאן", "ועד", "שלש", "שנים", "הרי", "היא", "שלי", "הרי", "היא", "שלו", "וכך", "היה", "ביתוס", "בן", "זונין", "עושה", "ע\"פ", "חכמים:"]
def paragraph3 : List String := ["גמ׳", "מי", "אוכל", "פירות", "רב", "הונא", "אמר", "מוכר", "אוכל", "פירות", "רב", "ענן", "אמר", "משלשין", "את", "הפירות", "ולא", "פליגי", "הא", "דאמר", "לכי", "מייתית", "קני", "הא", "דאמר", "לכי", "מייתית", "קני", "מעכשיו"]

def words : List String := paragraph2 ++ paragraph3
def buyer (retro paid : Bool) := retro && paid
def inDoubt (retro : Bool) := buyer retro true ≠ buyer retro false

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 51).take 2 = ["רב", "הונא"]) else
  if p = «rav-anan» then decide ((words.drop 57).take 2 = ["רב", "ענן"]) else
  false

theorem textualCase (retro : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-anan» = true ∧
     (words.drop 1).take 8 = ["מכר", "לו", "את", "השדה", "ונתן", "לו", "מקצת", "דמים"] ∧
     (words.drop 51).take 12 = ["רב", "הונא", "אמר", "מוכר", "אוכל", "פירות", "רב", "ענן", "אמר", "משלשין", "את", "הפירות"]) ∧
    (inDoubt retro ↔ retro = true) := by
  refine ⟨by decide, ?_⟩
  cases retro <;> unfold inDoubt buyer <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-anan» = true ∧
     (words.drop 63).take 2 = ["ולא", "פליגי"] ∧
     (words.drop 65).take 11 = ["הא", "דאמר", "לכי", "מייתית", "קני", "הא", "דאמר", "לכי", "מייתית", "קני", "מעכשיו"]) ∧
    ((∀ paid, buyer r paid = false) ↔ ¬ inDoubt r) := by
  refine ⟨by decide, ?_⟩
  rw [(textualCase r).2]
  constructor
  · intro h e; subst r; exact Bool.false_ne_true (h true).symm
  · intro h paid; cases r <;> simp_all [buyer]

end Talmud.HunaAndAnanOnTheProducePendingPayment
