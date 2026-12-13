import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 47a:8-10. Ammi isolates a one-witness case with an admitted taking. Abba supplies payment on an obligatory but unavailable oath.
MODEL: Contrast immediate payment from testimony with payment including the failed-oath route. Hold all other defenses aside.
-/
namespace Talmud.MetalClaimOath
open Catalog

def test (v : Person) (respondent : Person) (includeDefault : Prop) (witnesses : Nat) (canSwear : Prop) := v=«rabbi-ammi» ∧ respondent=«rabbi-abba» ∧ (2≤witnesses ∨ includeDefault ∧ witnesses=1 ∧ ¬canSwear)

theorem criterion (c : Prop) (w : Nat) :
    test «rabbi-ammi» «rabbi-abba» True w c ∧ ¬test «rabbi-ammi» «rabbi-abba» False w c ↔ w=1 ∧ ¬c := by
  simp [test,«rabbi-ammi»,«rabbi-abba»] at * <;> grind

theorem boundary (w : Nat) :
    (∀ c : Prop, test «rabbi-ammi» «rabbi-abba» True w c) ↔ 2≤w := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h c
    simp [test,h]

end Talmud.MetalClaimOath
