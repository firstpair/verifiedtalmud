import VerifiedTalmud.Catalog
/-! 48b:5. Immediate and ultimate parties in the objection to collection. -/
namespace Talmud.GuarantorRecourse
open Catalog

def words : List String := ["ההוא", "דשכיב", "ושבק", "ערבא", "סבר", "רב", "פפא", "למימר", "הא", "נמי", "דלא", "לוסיף", "עלה", "הוא", "אמר", "ליה", "רב", "הונא", "בריה", "דרב", "יהושע", "לרב", "פפא", "אטו", "ערבא", "לאו", "בתר", "יתמי", "אזיל"]

inductive Party where | heirs | guarantor | estate deriving DecidableEq
open Party
def edge (p : Person) (a b : Party) :=
  ((p = «rav-pappa» ∨ p = «rav-huna-b-r-yehoshua») ∧ a = heirs ∧ b = guarantor) ∨
  (p = «rav-huna-b-r-yehoshua» ∧ a = guarantor ∧ b = estate)
theorem route : edge «rav-pappa» heirs guarantor ∧ ¬ edge «rav-pappa» heirs estate ∧
    edge «rav-huna-b-r-yehoshua» heirs guarantor ∧ edge «rav-huna-b-r-yehoshua» guarantor estate ∧ words[27]? = some "יתמי" := by
  simp [edge]
  decide
theorem onlyRoute (p : Person) (q : Party) :
    edge p heirs q ∧ edge p q estate ↔ p = «rav-huna-b-r-yehoshua» ∧ q = guarantor := by
  cases q <;> simp [edge] <;> grind

end Talmud.GuarantorRecourse
