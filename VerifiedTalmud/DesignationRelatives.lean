import VerifiedTalmud.Catalog
/-! 18b:6. Compare the four legal categories in the baraita, with the named exception isolated from the common cases. -/
namespace Talmud.DesignationRelatives
open Catalog

def words : List String := ["ת\"ש", "אין", "מוכרה", "לקרובים", "משום", "רבי", "אליעזר", "אמרו", "מוכרה", "לקרובים", "ושוין", "שמוכרה", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט"]

inductive Case where | relative | widow | divorced | released deriving DecidableEq
def admits (p : Option Person) (c : Case) := c ≠ .relative ∨ p = some «rabbi-eliezer-b-hyrcanus»
theorem split (c : Case) : (admits (some «rabbi-eliezer-b-hyrcanus») c ∧ ¬ admits none c) ↔ c = .relative := by
  cases c <;> simp [admits]
theorem common (c : Case) :
    (admits (some «rabbi-eliezer-b-hyrcanus») c ∧ admits none c) ↔ c = .widow ∨ c = .divorced ∨ c = .released := by
  cases c <;> simp [admits]
theorem quotation : words[6]? = some "אליעזר" ∧ words[10]? = some "ושוין" ∧
    admits (some «rabbi-eliezer-b-hyrcanus») .relative ∧ ¬ admits none .relative := by
  simp [words,admits]

end Talmud.DesignationRelatives
