import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 61a:9. Rav and Shmuel place the road exemption in different cases.
MODEL: Within the stated range of one to one hundred cubits model the high versus low categories and the presence of a qualifying public road. Hold other exemptions absent and treat the predicate as the quoted ground for exemption.
-/
namespace Talmud.PublicRoadExemptions
open Catalog

def test (v : Person) (h r : Prop) (d : Nat) := 0<d ∧ d≤100 ∧ (v=«rav» ∧ h ∧ r ∨ v=«shmuel-(amora)» ∧ (h ∨ r))

theorem criterion (h r : Prop) (d : Nat) (q : 0<d) (k : d≤100) :
    test «shmuel-(amora)» h r d ∧ ¬test «rav» h r d ↔ (h ↔ ¬r) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (h r : Prop) (d : Nat) (q : test «rav» h r d) :
    test «shmuel-(amora)» (¬h) r d ∧ test «shmuel-(amora)» h (¬r) d ∧ ¬test «shmuel-(amora)» (¬h) (¬r) d := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.PublicRoadExemptions
