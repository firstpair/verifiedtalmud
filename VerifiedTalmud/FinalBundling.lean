import VerifiedTalmud.Catalog
/-! 5:7:1–2. Index the gathering stages up to the last bundling. Later movement to the threshing floor does not repeat the final stage. -/
namespace Talmud.FinalBundling
open Catalog

def qualifies (p : Person) (i last : Nat) := p = «rabbi-yochanan-b-napacha» ∧ i ≤ last ∧ ¬ ∃ j, i < j ∧ j ≤ last
theorem endpoint (i n : Nat) : qualifies «rabbi-yochanan-b-napacha» i n ↔ i = n := by
  simp only [qualifies]
  constructor
  · rintro ⟨_,h,t⟩; apply Nat.le_antisymm h; apply Nat.le_of_not_gt; intro a; exact t ⟨n,by omega,Nat.le_refl _⟩
  · rintro rfl; exact ⟨True.intro,Nat.le_refl _,fun ⟨j,h,t⟩ => by omega⟩
theorem extra (i n : Nat) (h : qualifies «rabbi-yochanan-b-napacha» i n) :
    ¬ qualifies «rabbi-yochanan-b-napacha» i (n+1) ∧ qualifies «rabbi-yochanan-b-napacha» (i+1) (n+1) := by
  rw [endpoint] at h
  simp [endpoint,h]

end Talmud.FinalBundling
