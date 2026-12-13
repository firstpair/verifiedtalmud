import VerifiedTalmud.Catalog

namespace Talmud.AmosRevocation
open Catalog

/- SOURCE: Makkot 24a:28.
MODELING: Yose bar Hanina’s four decrees. Count the explicit Amos example as one distinct revocation and test the remaining balance at intermediate stages. -/

def account (p : Person) (total : Nat) (withdrawn : Nat) (left : Nat) := p=«rabbi-yose-b-chanina» ∧ total=4 ∧ 1≤withdrawn ∧ total=withdrawn+left

theorem afterAmos (total : Nat) (withdrawn : Nat) (left : Nat) : account «rabbi-yose-b-chanina» total withdrawn left → (withdrawn=1 ↔ left=3) := by
  unfold account at *
  grind

theorem completeRevocation (total : Nat) (withdrawn : Nat) (left : Nat) : account «rabbi-yose-b-chanina» total withdrawn left → left≤3 ∧ (left=0 ↔ withdrawn=4) := by
  unfold account at *
  grind

end Talmud.AmosRevocation
