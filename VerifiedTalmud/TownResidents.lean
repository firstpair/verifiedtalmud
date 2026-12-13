import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 5:5:1,3. Model leaving out part of a town which passed from
multiple to single ownership. Keep חמשים in the Mishnah and חמשה in
the Gemara distinct. Model Rav's access condition, not Mana's objection.
-/

namespace Talmud.TownResidents
open Catalog

structure Reserve where
  residents : Nat
  courtyards : Nat
  /-- Number of those courtyards having two suitable houses. -/
  paired : Nat
  accessible : Prop

def size (sage : Person) (r : Reserve) :=
  (sage = «rabbi-yehudah-b-ilai» ∧ 50 ≤ r.residents) ∨
  (sage = «shimon-bar-yochai» ∧ 3 ≤ r.paired)

def usable (reporter : Person) (threshold : Nat) (r : Reserve) :=
  (reporter = «simeon-b-hiyya» ∨ reporter = «rebbi-abba-b-rebbi-mamal») ∧
    r.accessible ∧ threshold ≤ r.residents

theorem readingSensitive (r : Reserve) :
    (usable «simeon-b-hiyya» 5 r ∧ ¬usable «simeon-b-hiyya» 50 r) ↔
    r.accessible ∧ 5 ≤ r.residents ∧ r.residents < 50 := by
  simp [usable]
  grind

theorem accessFailure (r : Reserve) (large : size «rabbi-yehudah-b-ilai» r) :
    ¬usable «rebbi-abba-b-rebbi-mamal» 50 r ↔ ¬ r.accessible := by
  simp [size, «rabbi-yehudah-b-ilai», «shimon-bar-yochai»] at large
  simp [usable, large]

theorem headcountInsufficient (n : Nat) (hn : 50 ≤ n) :
    ∃ r s : Reserve, r.residents = n ∧ s.residents = n ∧
      r.courtyards = s.courtyards ∧ size «rabbi-yehudah-b-ilai» r ∧
      size «rabbi-yehudah-b-ilai» s ∧ size «shimon-bar-yochai» r ∧
      ¬size «shimon-bar-yochai» s := by
  refine ⟨⟨n,3,3,True⟩, ⟨n,3,2,True⟩, rfl, rfl, rfl,
    Or.inl ⟨rfl, hn⟩, Or.inl ⟨rfl, hn⟩, Or.inr ⟨rfl, Nat.le_refl 3⟩, ?_⟩
  simp [size, «rabbi-yehudah-b-ilai», «shimon-bar-yochai»]

theorem smallReserve (n : Nat) (lo : 6 ≤ n) (hi : n < 50) :
    ∃ r : Reserve, r.residents = n ∧ size «shimon-bar-yochai» r ∧
      ¬size «rabbi-yehudah-b-ilai» r ∧ 2*r.paired ≤ n := by
  refine ⟨⟨n,3,3,True⟩, rfl, Or.inr ⟨rfl, Nat.le_refl 3⟩, ?_, lo⟩
  simp [size, «rabbi-yehudah-b-ilai», «shimon-bar-yochai», hi]

end Talmud.TownResidents
