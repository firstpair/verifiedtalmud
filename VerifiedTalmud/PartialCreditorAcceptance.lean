import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 22b:6-7. The reply to Rav Pappa separates agreement on a delay from agreement to wait for majority.
MODEL: Treat the two time constraints independently as minimum waits, using thirty days from the translation. No assumptions about which cutoff is later.
-/
namespace Talmud.PartialCreditorAcceptance
open Catalog

def test (v : Person) (m t : Nat) := v=«rav-pappa» ∧ (30≤t ∧ t<m)

theorem criterion (m t : Nat) (q : test «rav-pappa» m t) :
    30<m ∧ test «rav-pappa» m 30 := by
  simp [test] at * <;> grind

theorem boundary (m t k : Nat) (q : test «rav-pappa» m t) :
    test «rav-pappa» m (t+k) ↔ k<m-t := by
  simp [test] at * <;> grind

end Talmud.PartialCreditorAcceptance
