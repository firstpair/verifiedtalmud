import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 10a:13. Rabbi Dostai contrasts the uncertainty of a royal audience with the merit of giving a peruta to the poor.
MODEL: Model the human route through acceptance a and admission r. Model the stated charitable route by a positive number n of perutot. No assertion of monetary equivalence.
-/
namespace Talmud.DostaiAudienceContrast
open Catalog

def test (v : Person) (u a r : Prop) (n : Nat) := v=«rabbi-dostai-b-r-yannai» ∧ ((u ∧ 0<n) ∨ (¬u ∧ a ∧ r))

theorem criterion (a r : Prop) (n : Nat) :
    test «rabbi-dostai-b-r-yannai» True a r n ∧ ¬test «rabbi-dostai-b-r-yannai» False a r n ↔ 0<n ∧ (¬a ∨ ¬r) := by
  simp [test] at * <;> grind

theorem boundary (a r : Prop) (n : Nat) (h : test «rabbi-dostai-b-r-yannai» False a r n) :
    (test «rabbi-dostai-b-r-yannai» True a r n ↔ 0<n) ∧ ¬test «rabbi-dostai-b-r-yannai» False a (¬r) n := by
  simp [test] at * <;> grind

end Talmud.DostaiAudienceContrast
