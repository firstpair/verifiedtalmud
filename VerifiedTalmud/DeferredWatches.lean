import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 2:4:4.
MODEL: Count eligible watches rather than assigning prices or quantities.
The active watch is a member of the roster. Model the one-day date and
the seven-day window as different predicates on one-based days.
-/

namespace Talmud.DeferredWatches
open Catalog

def share (teacher : Person) (total active i : Nat) : Prop :=
  i < total ∧ (teacher = «rabbi-yochanan-b-napacha» ∨
    (teacher = «rabbi-shimon-b-lakish» ∧ i = active))

theorem contested (n a i : Nat) :
    (share «rabbi-yochanan-b-napacha» n a i ∧
      ¬ share «rabbi-shimon-b-lakish» n a i) ↔ i < n ∧ i ≠ a := by
  simp [share,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]
  grind

theorem noDifference (n a : Nat) (ha : a < n) :
    (∀ i, share «rabbi-yochanan-b-napacha» n a i ↔
      share «rabbi-shimon-b-lakish» n a i) ↔ n = 1 := by
  constructor
  · intro h
    have k : ∀ i, i < n → i = a := by
      intro i e
      exact Classical.byContradiction fun d =>
        let f := (contested n a i).mpr ⟨e,d⟩
        f.2 ((h i).mp f.1)
    have e := k 0 (by omega)
    have last := k (n-1) (by omega)
    omega
  · intro h i
    simp [share,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]
    omega

def window (authority : Person) (day : Nat) : Prop :=
  authority = «rabbi-yochanan-b-napacha» ∧ 1 ≤ day ∧ day ≤ 7

theorem additionalDays (d : Nat) :
    (window «rabbi-yochanan-b-napacha» d ∧ d ≠ 1) ↔
    ∃ offset, offset < 6 ∧ d = 2+offset := by
  constructor
  · rintro ⟨⟨_,_,_⟩,_⟩
    exact ⟨d-2,by omega,by omega⟩
  · rintro ⟨_,_,rfl⟩
    exact ⟨⟨rfl,by omega,by omega⟩,by omega⟩

theorem separateTests (n a i : Nat) (hi : i < n) (hne : i ≠ a) :
    window «rabbi-yochanan-b-napacha» 2 ∧
    share «rabbi-yochanan-b-napacha» n a i ∧ ¬ share «rabbi-shimon-b-lakish» n a i := by
  exact ⟨⟨rfl,by decide,by decide⟩,(contested n a i).mpr ⟨hi,hne⟩⟩

end Talmud.DeferredWatches
