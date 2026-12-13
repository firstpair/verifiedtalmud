import VerifiedTalmud.Catalog

namespace Talmud.CombinedFoods
open Catalog

/- SOURCE: Jerusalem Nazir 6:1:1,8.
MODELING: Two questions kept separate. Bread soaked in wine is modeled by additive volumes with wine present. For the later overlap, independent case tallies are arithmetic only, without inferring legal aggregation. -/

def mixed (a : Person) (u wine bread : Nat) :=
  a = Person.akiva ∧ 0 < wine ∧ u ≤ wine + bread

theorem needed (u wine bread : Nat) (h : 0 < wine) :
    mixed Person.akiva u wine bread ↔ u - wine ≤ bread := by
  simp [mixed,h]
  omega

theorem boundary (u wine : Nat) (pos : 0 < wine) (low : wine < u) :
    mixed Person.akiva u wine (u-wine) ∧ ¬ mixed Person.akiva u wine (u-wine-1) := by
  rw [needed _ _ _ pos, needed _ _ _ pos]
  omega

def chain (speaker source first second : Person) (single overlap high low : Nat) :=
  speaker = «rebbi-yasa-b-rebbi-yasas-daughter» ∧ source = «rabbi-yirmeyah» ∧
  first = «rabbi-yochanan-b-napacha» ∧ second = «rabbi-shimon-b-lakish» ∧
  high = single + 2*overlap ∧ low = single + overlap

theorem inverse (a b : Nat) :
    (∃ s o, chain «rebbi-yasa-b-rebbi-yasas-daughter» «rabbi-yirmeyah»
      «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» s o a b) ↔
    b ≤ a ∧ a ≤ 2*b := by
  simp only [chain, true_and]
  constructor
  · rintro ⟨s,o,h⟩
    omega
  · intro h
    exact ⟨2*b-a,a-b,by omega⟩

theorem recover (s o a b : Nat) (h : chain «rebbi-yasa-b-rebbi-yasas-daughter»
    «rabbi-yirmeyah» «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» s o a b) :
    o = a-b ∧ s = 2*b-a := by
  unfold chain at h
  omega

end Talmud.CombinedFoods
