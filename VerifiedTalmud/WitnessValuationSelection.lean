import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 43b:8. Shmuel adopts Rabbi Akiva’s claim-date rule subject to the earlier liability established by witnesses.
MODEL: Use values a at the earlier event and b at claim. Compare assessed amounts x without supposing prices rose.
-/
namespace Talmud.WitnessValuationSelection
open Catalog

def test (v w : Person) (e : Prop) (a b x : Nat) := v=«shmuel-(amora)» ∧ w=«rabbi-akiva» ∧ ((e ∧ x=a) ∨ (¬e ∧ x=b))

theorem criterion (a b x : Nat) :
    test «shmuel-(amora)» «rabbi-akiva» True a b x ∧ test «shmuel-(amora)» «rabbi-akiva» False a b x ↔ a=b ∧ x=b := by
  simp [test,«shmuel-(amora)»,«rabbi-akiva»] at * <;> grind

theorem boundary (e : Prop) (a b x y : Nat) (h : test «shmuel-(amora)» «rabbi-akiva» e a b x) (q : test «shmuel-(amora)» «rabbi-akiva» (¬e) a b y) :
    x+y=a+b ∧ (x<y ↔ (e ∧ a<b) ∨ (¬e ∧ b<a)) := by
  simp [test,«shmuel-(amora)»,«rabbi-akiva»] at * <;> grind

end Talmud.WitnessValuationSelection
