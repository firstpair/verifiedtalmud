import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 59a:15-16. Rabbi Yose deducts the midwife and by implication food. Ben Azzai’s food deduction need not include the midwife.
MODEL: Compare the husband’s proposed recovery with and without that saving. Require supported deductions within the gross assessment.
-/
namespace Talmud.SavedMidwifeCosts
open Catalog

def test (v : Person) (gross food fee award : Nat) := v=«rabbi-yose-b-chalafta» ∧ award+food+fee=gross ∨ v=«shimon-b-azzai» ∧ award+food=gross

theorem criterion (g f m a b : Nat) (h : test «rabbi-yose-b-chalafta» g f m a) (k : test «shimon-b-azzai» g f m b) :
    b=a+m ∧ (a=b ↔ m=0) := by
  simp [test,«rabbi-yose-b-chalafta»,«shimon-b-azzai»] at * <;> grind

theorem boundary (g f m b : Nat) (h : test «shimon-b-azzai» g f m b) :
    (∃ a, test «rabbi-yose-b-chalafta» g f m a) ↔ m≤b := by
  constructor
  · rintro ⟨a,k⟩
    simp [test,«rabbi-yose-b-chalafta»,«shimon-b-azzai»] at * <;> omega
  · intro k
    exact ⟨b-m,by simp [test,«rabbi-yose-b-chalafta»,«shimon-b-azzai»] at * <;> omega⟩

end Talmud.SavedMidwifeCosts
