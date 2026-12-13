import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 79a:9-10. Rav preserves the principal for replacement purchase while Shmuel allows a rental from the proceeds.
MODEL: Test feasibility of completing the journey using sale proceeds alone. Compare available funds with replacement price and rental cost, ignoring other remedies.
-/
namespace Talmud.DonkeyPrincipalGap
open Catalog

def test (v : Person) (s p r : Nat) := p≤s ∨ v=«shmuel-(amora)» ∧ r≤s

theorem criterion (s p r : Nat) :
    (test «shmuel-(amora)» s p r ∧ ¬test «rav» s p r) ↔ r≤s ∧ s<p := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (s p r k : Nat) (q : test «shmuel-(amora)» s p r) (h : ¬test «rav» s p r) :
    (test «rav» (s+k) p r ↔ p-s≤k) ∧ test «shmuel-(amora)» (s+k) p r := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.DonkeyPrincipalGap
