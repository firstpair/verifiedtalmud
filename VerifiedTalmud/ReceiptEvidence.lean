import VerifiedTalmud.Catalog
/-! 31b:3. SOURCE Rava’s objection concerning receipts. MODELING signatures require authentication, absent witnesses leave two custody alternatives. -/
namespace Talmud.ReceiptEvidence
open Catalog

def accepted (p : Person) (signed verified third attached : Prop) :=
  p = «rava» ∧ ((signed ∧ verified) ∨ (¬ signed ∧ (third ∨ attached)))

theorem thirdMatters (s v a : Prop) :
    accepted «rava» s v True a ∧ ¬ accepted «rava» s v False a ↔ ¬ s ∧ ¬ a := by
  unfold accepted
  grind

theorem authentication (v t a : Prop) : accepted «rava» True v t a ↔ v := by simp [accepted]

theorem sameProof (v : Prop) : accepted «rava» False v True False ↔ accepted «rava» False v False True := by
  simp [accepted]

end Talmud.ReceiptEvidence
