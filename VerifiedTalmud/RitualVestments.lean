import VerifiedTalmud.Catalog

namespace Talmud.RitualVestments
open Catalog

/- SOURCE: Zevachim 17b:6.
MODELING: Avuh reports Yoḥanan. The alternate attribution is not combined into that chain. The vestment test concerns capacity for service, not permanent personal status or all conditions of validity. -/

def report (via source : Person) (required worn : Nat → Prop) (capacity : Prop) :=
  via = «rabbi-avuha» ∧ source = «rabbi-yochanan-b-napacha» ∧
  (capacity ↔ ∀ i, required i → worn i)

theorem failure {r w : Nat → Prop} {c : Prop} (h : report «rabbi-avuha» «rabbi-yochanan-b-napacha» r w c) :
    ¬ c ↔ ∃ i, r i ∧ ¬ w i := by
  rw [h.2.2]
  simp

theorem oneRepair {r w : Nat → Prop} {c : Prop} (i : Nat)
    (h : report «rabbi-avuha» «rabbi-yochanan-b-napacha» r
      (fun j => w j ∨ i = j) c) :
    c ↔ ∀ j, r j → ¬ w j → i = j := by
  rw [h.2.2]
  constructor
  · exact fun all j need miss => (all j need).resolve_left miss
  · intro only j need
    by_cases e : w j
    · exact Or.inl e
    · exact Or.inr (only j need e)

theorem twoMissing {r w : Nat → Prop} {c : Prop} (i a b : Nat) (ne : a ≠ b)
    (ha : r a ∧ ¬ w a) (hb : r b ∧ ¬ w b)
    (h : report «rabbi-avuha» «rabbi-yochanan-b-napacha» r
      (fun j => w j ∨ i = j) c) : ¬ c := by
  intro yes
  have one := (oneRepair i h).mp yes
  exact ne ((one a ha.1 ha.2).symm.trans (one b hb.1 hb.2))

end Talmud.RitualVestments
