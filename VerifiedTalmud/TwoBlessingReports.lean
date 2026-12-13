import VerifiedTalmud.Catalog
/-! 40a:10. TRANSMISSION Both the practical ruling and the explanation of Rabbi Yehuda carry an alternative attribution. Preserve the alternatives independently. -/
namespace Talmud.TwoBlessingReports
open Catalog

abbrev witness (p : Person) := p = «rav-zera» ∨ p = «rebbi-hananiah-b-pappus»
def fit (ruling reason : Person) := witness ruling ∧ witness reason

theorem alternatives (p : Person) (h : p = «rav-zera» ∨ p = «rebbi-hananiah-b-pappus») :
    ∃ q, fit p q ∧ p ≠ q ∧ fit q p ∧ (p = «rebbi-hananiah-b-pappus» ∨ q = «rebbi-hananiah-b-pappus») := by
  rcases h with rfl|rfl
  · exact ⟨«rebbi-hananiah-b-pappus»,by unfold fit; decide⟩
  · exact ⟨«rav-zera»,by unfold fit; decide⟩

theorem determine (p q : Person) (h : fit p q) :
    p = q ↔ (p = «rav-zera» ↔ q = «rav-zera») := by
  rcases h with ⟨a|a,b|b⟩ <;> subst p <;> subst q <;> decide

end Talmud.TwoBlessingReports
