import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 37b:3-4. Abaye challenges a general inference from Rabbi Akiva’s restitution requirement by citing the collapsed-house ruling.
MODEL: Distinguish requiring payment under uncertainty from displacing possession in inheritance. Test the proposed bridge instead of assuming it.
-/
namespace Talmud.RestitutionPossessionBridge
open Catalog

def test (v w : Person) (r h b : Prop) := v=«abaye» ∧ w=«rabbi-akiva» ∧ ((b ∧ r → h))

theorem criterion (r h : Prop) :
    test «abaye» «rabbi-akiva» r h False ∧ ¬test «abaye» «rabbi-akiva» r h True ↔ r ∧ ¬h := by
  simp [test,«abaye»,«rabbi-akiva»] at * <;> grind

theorem boundary (h b : Prop) (q : test «abaye» «rabbi-akiva» True h b) :
    ¬test «abaye» «rabbi-akiva» True (¬h) b ↔ b := by
  simp [test,«abaye»,«rabbi-akiva»] at * <;> grind

end Talmud.RestitutionPossessionBridge
