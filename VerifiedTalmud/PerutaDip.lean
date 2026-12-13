import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 27a:19-23. Rava’s proposed price movement is refined into a fall and recovery between loss and discovery.
MODEL: Discrete times with value in perutot. Contrast endpoint and continuous readings as reformulations in the discussion, not both attributed as final rulings.
-/
namespace Talmud.PerutaDip
open Catalog

def endpoints (speaker : Person) (price : Nat → Nat) (last : Nat) :=
  speaker=«rava» ∧ 0<price 0 ∧ 0<price last

theorem interior (p : Nat → Nat) (n : Nat) (h : endpoints «rava» p n) :
    ¬(∀ i, i≤n → 0<p i) ↔ ∃ i, 0<i ∧ i<n ∧ p i=0 := by
  constructor
  · intro k; apply Classical.byContradiction; intro e; apply k; intro i u; by_cases m:i=0
    · exact m.symm ▸ h.2.1
    · by_cases r:i=n
      · rw [r]; exact h.2.2
      · by_cases z:p i=0
        · exact False.elim (e ⟨i,by omega,by omega,z⟩)
        · omega
  · rintro ⟨i,x,y,z⟩ k; have a:=k i (by omega); omega

theorem minimum (n : Nat) :
    (∃ p, endpoints «rava» p n ∧ ¬(∀ i, i≤n → 0<p i)) ↔ 2≤n := by
  constructor
  · rintro ⟨p,h,k⟩; obtain ⟨i,u,v,_⟩:=(interior p n h).mp k; omega
  · intro h; refine ⟨fun i => if i=1 then 0 else 1,by simp [endpoints,show n≠1 by omega],?_⟩; intro k; have a:=k 1 (by omega); simp at a

end Talmud.PerutaDip
