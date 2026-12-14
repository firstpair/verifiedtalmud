import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 47b:8-15. Rav distinguishes slipping on produce from injury by eating it.
MODEL: Model the two competing readings of the wheat report by separating the earlier consumption from the cause of injury. With unauthorized placement and injury fixed, let s denote slipping as cause and e denote eating as cause.
-/
namespace Talmud.ProduceInjuryCause
open Catalog

def test (v : Person) (s e l : Prop) := v=«rav» ∧ ((s ↔ ¬e) ∧ (l ↔ s))

theorem criterion (s e l : Prop) (h : test «rav» s e l) (q : l) :
    s ∧ ¬e ∧ ¬test «rav» e s l := by
  simp [test] at * <;> grind

theorem boundary (s l e : Prop) (h : test «rav» s e l) :
    test «rav» (¬s) (¬e) (¬l) ∧ ¬test «rav» s e (¬l) := by
  simp [test] at * <;> grind

end Talmud.ProduceInjuryCause
