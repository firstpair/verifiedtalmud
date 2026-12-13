import VerifiedTalmud.Catalog

namespace Talmud.WineSequence
open Catalog

/- SOURCE: Pesachim 103a:6–8.
MODELING: Rava attributes two reports to Meir and Judah. Use one-based positions for Grace, light and spices. Havdala is always fourth. The two alternatives within each report are school positions. -/

def order (report : Person) (g l s : Nat) :=
  (report = «rabbi-meir» ∧ l=1 ∧ ((g=2 ∧ s=3) ∨ (s=2 ∧ g=3))) ∨
  (report = «rabbi-yehudah-b-ilai» ∧ g=1 ∧ ((l=2 ∧ s=3) ∨ (s=2 ∧ l=3)))

theorem first (p : Person) (g l s : Nat) (h : order p g l s) :
    (p = «rabbi-meir» ↔ l=1) ∧ (p = «rabbi-yehudah-b-ilai» ↔ g=1) := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold order at h
  grind

theorem spicePriority (p : Person) (g l s : Nat) (h : order p g l s) :
    s < l ↔ p = «rabbi-yehudah-b-ilai» ∧ s=2 := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold order at h
  grind

theorem secondInsufficient :
    (∃ g l, order «rabbi-meir» g l 2) ∧ (∃ g l, order «rabbi-yehudah-b-ilai» g l 2) := by
  exact ⟨⟨3,1,by simp [order]⟩,⟨1,3,by simp [order]⟩⟩

end Talmud.WineSequence
