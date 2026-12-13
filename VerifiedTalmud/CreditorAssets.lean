import VerifiedTalmud.Catalog

namespace Talmud.CreditorAssets
open Catalog

/- SOURCE: Ketubot 86a:6–7.
MODELING: Use Amemar’s report from Hama. Assume two equal claims, one suitable plot, and either cash sufficient for the creditor or no cash. Count awards of the plot only. -/

def allocation (r p : Person) (cash creditor wife : Prop) := r=«amemar» ∧ p=«rav-hama» ∧ (creditor ↔ ¬cash) ∧ (wife ↔ cash)

theorem unique (a b c : Prop) (h : allocation «amemar» «rav-hama» a b c) : ¬(b ↔ c) := by
  unfold allocation at *
  grind

theorem change (x y z w : Prop) (h : allocation «amemar» «rav-hama» False x y) (k : allocation «amemar» «rav-hama» True z w) : x ∧ ¬y ∧ ¬z ∧ w := by
  unfold allocation at *
  grind

end Talmud.CreditorAssets
