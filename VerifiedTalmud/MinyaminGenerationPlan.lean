import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 76b:3. Rabbi Yehuda reports Minyamin’s plan to reach an eligible grandson through equal-generation pairings.
MODEL: Beginning with two first-generation converts, model each equal-generation pair’s child as one generation later. Test the described three generations only. No general rule for unequal parents.
-/
namespace Talmud.MinyaminGenerationPlan
open Catalog

def test (v : Person) (p s g h : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (p=1 ∧ s=p+1 ∧ g=s+1 ∧ h=s)

theorem criterion (p s g h : Nat) (q : test «rabbi-yehudah-b-ilai» p s g h) :
    p<s ∧ s<3 ∧ h<3 ∧ g=3 := by
  simp [test] at * <;> grind

theorem boundary (p s g h : Nat) (q : test «rabbi-yehudah-b-ilai» p s g h) :
    g-p=2 ∧ ¬test «rabbi-yehudah-b-ilai» p s g p ∧ ¬test «rabbi-yehudah-b-ilai» p h h h := by
  simp [test] at * <;> grind

end Talmud.MinyaminGenerationPlan
