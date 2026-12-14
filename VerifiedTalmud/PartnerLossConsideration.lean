import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 11b:12-13. Rav Ashi challenges detaching an ox at cost to its partner and the reply cites exceptional personal standing.
MODEL: Model the loss argument rather than a binding ruling. Treat acceptance of one’s own costs and a partner’s outstanding loss separately. Test the reply as an override.
-/
namespace Talmud.PartnerLossConsideration
open Catalog

def test (v : Person) (p o s : Prop) := v=«rav-ashi» ∧ ((o ∧ p ∧ ¬s))

theorem criterion (o p s : Prop) :
    test «rav-ashi» p o False ∧ ¬test «rav-ashi» p o s ↔ p ∧ o ∧ s := by
  simp [test] at * <;> grind

theorem boundary (p o s : Prop) (h : test «rav-ashi» p o s) :
    ¬test «rav-ashi» False o s ∧ ¬test «rav-ashi» p o True ∧ p ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.PartnerLossConsideration
