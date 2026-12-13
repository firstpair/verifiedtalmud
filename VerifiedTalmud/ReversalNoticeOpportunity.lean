import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 3b:11-12. Rabbi Akiva answers Ben Azzai by distinguishing possible notice at home from unavailable notice overseas.
MODEL: Analyze the force of the distinction, not a conclusive exemption. In the contrasted settings set possible notice to home only and actual hearing to imply opportunity. No claim about all travelers.
-/
namespace Talmud.ReversalNoticeOpportunity
open Catalog

def test (v w : Person) (h p a : Prop) := v=«rabbi-akiva» ∧ w=«shimon-b-azzai» ∧ ((p ↔ h) ∧ (a → p))

theorem criterion (h p : Prop) (q : test «rabbi-akiva» «shimon-b-azzai» h p True) :
    h ∧ ¬test «rabbi-akiva» «shimon-b-azzai» False p False := by
  simp [test,«rabbi-akiva»,«shimon-b-azzai»] at * <;> grind

theorem boundary (h p : Prop) :
    test «rabbi-akiva» «shimon-b-azzai» h p False ∧ ¬test «rabbi-akiva» «shimon-b-azzai» h p True ↔ ¬h ∧ ¬p := by
  simp [test,«rabbi-akiva»,«shimon-b-azzai»] at * <;> grind

end Talmud.ReversalNoticeOpportunity
