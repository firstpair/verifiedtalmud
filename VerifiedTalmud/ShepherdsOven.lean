import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 1:5:1,6–7.
MODEL: Separate the human-use screen for dough from the issue of
how many loaves may be baked. Assume a genuine meal requirement today
and the benefit of baking with a full oven described in the teaching.
-/

namespace Talmud.ShepherdsOven
open Catalog

def oven (teacher : Person) (need capacity bake : Nat) :=
  teacher = «rabbi-shimon-b-elazar» ∧ 0 < need ∧ need ≤ bake ∧ bake ≤ capacity

theorem gain (n c : Nat) :
    (∃ b, oven «rabbi-shimon-b-elazar» n c b ∧ b > n) ↔ 0 < n ∧ n < c := by
  constructor
  · rintro ⟨_,⟨_,_,_,_⟩,_⟩
    omega
  · intro h
    exact ⟨c,⟨rfl,by omega,by omega,by omega⟩,by omega⟩

theorem spareCapacity (n c k : Nat) (hn : 0 < n) (hc : n ≤ c) :
    oven «rabbi-shimon-b-elazar» n c (n+k) ↔ k ≤ c-n := by
  simp [oven,hn]
  omega

theorem fullOnly (n c b : Nat) (h : oven «rabbi-shimon-b-elazar» n c b) :
    (∀ x, oven «rabbi-shimon-b-elazar» n c x → x-n ≤ b-n) ↔ b = c := by
  have hc := h.2.2
  constructor
  · intro all
    have := all c ⟨rfl,h.2.1,by omega,by omega⟩
    omega
  · rintro rfl x hx
    exact Nat.sub_le_sub_right hx.2.2.2 n

def excluded (reporter authority : Person) (intended : Bool) :=
  reporter = «rabbi-ammi» ∧ authority = «rabbi-chiyya» ∧ intended = false

theorem noShapeRule (shape : Bool) :
    ¬ ∀ intended, excluded «rabbi-ammi» «rabbi-chiyya» intended ↔ shape = true := by
  intro h
  have e := (h true).mpr ((h false).mp ⟨rfl,rfl,rfl⟩)
  exact Bool.false_ne_true e.2.2.symm

end Talmud.ShepherdsOven
