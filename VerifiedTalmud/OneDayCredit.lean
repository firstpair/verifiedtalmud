import VerifiedTalmud.Catalog

namespace Talmud.OneDayCredit
open Catalog

/- SOURCE: Chagigah 5b:21–22.
MODELING: Credit in the homily is compared with actual study days. No value is assigned at zero and no historical length of a year is assumed. -/

def teaching (who : Person) (year : Nat) (credit : Nat → Nat) :=
  who = «rabbi-yochanan-b-napacha» ∧ ∀ d, 1 ≤ d → d ≤ year → credit d = year

theorem excess {y f} (h : teaching «rabbi-yochanan-b-napacha» y f) (d : Nat)
    (pos : 0 < d) (le : d ≤ y) : f d > d ↔ d < y := by
  rw [h.2 d pos le]

theorem indistinguishable {y f} (h : teaching «rabbi-yochanan-b-napacha» y f)
    (many : 1 < y) : ∃ a b, a < b ∧ f a = f b := by
  exact ⟨1,y,many,(h.2 1 (by decide) (by omega)).trans (h.2 y (by omega) (by omega)).symm⟩

theorem zeroOpen (y n : Nat) :
    ∃ f, teaching «rabbi-yochanan-b-napacha» y f ∧ f 0 = n := by
  refine ⟨fun d => if d = 0 then n else y,⟨rfl,?_⟩,by simp⟩
  intro d p _
  simp [show d ≠ 0 by omega]

end Talmud.OneDayCredit
