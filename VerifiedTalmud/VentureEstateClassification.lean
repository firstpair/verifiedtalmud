import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 104b:16. Rava rejects the classification as inherited movables for the joint venture upon the manager’s death.
MODEL: Model the two proposals for that property only, keeping the other speaker unindexed. The flag selects Rava’s treatment. No general conclusion about orphan debt liens is inferred from the English gloss.
-/
namespace Talmud.VentureEstateClassification
open Catalog

def test (v : Person) (r d m : Prop) := v=«rava» ∧ ((d → (m ↔ ¬r)))

theorem criterion (d m : Prop) :
    test «rava» True d m ∧ test «rava» False d m ↔ ¬d := by
  simp [test] at * <;> grind

theorem boundary (r d m : Prop) (h : test «rava» r d m) (q : d) :
    test «rava» (¬r) d (¬m) ∧ ¬test «rava» r d (¬m) := by
  simp [test] at * <;> grind

end Talmud.VentureEstateClassification
