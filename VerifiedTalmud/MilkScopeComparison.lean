import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 113a:18-19. Rabbi Akiva’s exclusions and Rabbi Yose the Galilean’s maternal milk limitation are compared.
MODEL: Restrict to species subject to the carcass rule with otherwise qualifying milk. The alternatives are domestic mammal, wild mammal and bird. Test only the stated Torah-level reasoning.
-/
namespace Talmud.MilkScopeComparison
open Catalog

def test (v : Person) (b w : Prop) := ¬b ∧ (v=«rabbi-yose-hagelili» ∨ v=«rabbi-akiva» ∧ ¬w)

theorem criterion (b w : Prop) :
    test «rabbi-yose-hagelili» b w ∧ ¬test «rabbi-akiva» b w ↔ ¬b ∧ w := by
  simp [test,«rabbi-akiva»,«rabbi-yose-hagelili»] at * <;> grind

theorem boundary (b w : Prop) :
    ¬test «rabbi-yose-hagelili» b w ∧ ¬test «rabbi-akiva» b w ↔ b := by
  simp [test,«rabbi-akiva»,«rabbi-yose-hagelili»] at * <;> grind

end Talmud.MilkScopeComparison
