import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 59a:9-11. Rav and Shmuel maintain the deferred betrothal even after the money is spent.
MODEL: Assume the thirty days have passed with no rival betrothal or retraction. Test the stated grounds against the comparisons to a deposit and a loan. Require the recipient’s own control and original betrothal purpose and track only feasible expenditures.
-/
namespace Talmud.ConsumedBetrothalFunds
open Catalog

def test (v w : Person) (c p : Prop) (m s : Nat) := v=«rav» ∧ w=«shmuel-(amora)» ∧ (c ∧ p ∧ s≤m)

theorem criterion (c p : Prop) (m s : Nat) (h : test «rav» «shmuel-(amora)» c p m s) :
    test «rav» «shmuel-(amora)» c p m m ∧ ¬test «rav» «shmuel-(amora)» False p m s ∧ ¬test «rav» «shmuel-(amora)» c False m s := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (c p : Prop) (m s k : Nat) (h : test «rav» «shmuel-(amora)» c p m s) :
    test «rav» «shmuel-(amora)» c p m (s+k) ↔ k≤m-s := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.ConsumedBetrothalFunds
