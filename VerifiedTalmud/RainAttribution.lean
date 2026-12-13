import VerifiedTalmud.Catalog

namespace Talmud.RainAttribution
open Catalog

/- SOURCE: Taanit 4a:14–15.
MODELING: Use arbitrary ordered ticks and treat the assumed identification of requesting and mentioning as equality of first times. Distinguishing them allows equality but does not require it. First version only. -/

def compatible (p : Person) (mention request : Nat) :=
  (p = rava ∧ mention = request) ∨ (p = abaye ∧ mention ≤ request)

theorem exclusive (m r : Nat) :
    (compatible abaye m r ∧ ¬ compatible rava m r) ↔ m < r := by
  have ne : rava ≠ abaye := by decide
  simp [compatible,ne,Ne.symm ne]
  <;> omega

theorem timing (first last : Nat) (h : first < last) :
    compatible rava last last ∧ compatible abaye last last ∧
    compatible abaye first last ∧ ¬ compatible rava first last := by
  exact ⟨Or.inl ⟨rfl,rfl⟩, Or.inr ⟨rfl,Nat.le_refl _⟩,(exclusive first last).mpr h⟩

end Talmud.RainAttribution
