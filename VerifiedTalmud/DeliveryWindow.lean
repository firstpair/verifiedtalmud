import VerifiedTalmud.Catalog

namespace Talmud.DeliveryWindow
open Catalog

/- SOURCE: Jerusalem Gittin 7:8:1–2. For "write and deliver
... if I do not come", writing early and delivering late is
disputed. The Gemara questions the explanation by word order.

MODELING: days are abstract ticks. The cutoff is the first
instant after twelve months. Assume no return and writing
no later than delivery. Compare two timing tests only. -/
def timing (p : Option Person) (cut write give : Nat) :=
  cut ≤ give ∧ ((p = none ∧ cut ≤ write) ∨ p = some «rabbi-yose-b-chalafta»)

theorem dispute_window (c w d : Nat) :
    (timing (some «rabbi-yose-b-chalafta») c w d ∧ ¬ timing none c w d) ↔
    w < c ∧ c ≤ d := by
  simp [timing]
  omega

theorem ordered_test (c w d : Nat) (seq : w ≤ d) :
    (timing none c w d ↔ c ≤ w) ∧
    (timing (some «rabbi-yose-b-chalafta») c w d ↔ c ≤ d) := by
  simp [timing]
  omega

def wordingOnly (waive : Bool → Prop) (cut w d : Nat) :=
  (cut ≤ w ∨ waive true) ∧ (cut ≤ d ∨ waive true)

theorem objection (cut w d : Nat) (early : w < cut) (late : cut ≤ d)
    (waive : Bool → Prop) (accept : wordingOnly waive cut w d) :
    wordingOnly waive cut w w ∧ ¬ timing (some «rabbi-yose-b-chalafta») cut w w ∧
    timing (some «rabbi-yose-b-chalafta») cut w d := by
  simp [wordingOnly,timing] at *
  grind

/- SOURCE: :1. With both steps after the cutoff the death
sequence matters. A range of possible times is a modeling
device. Exclude simultaneity, about which no ruling is given. -/
def bothPossible (lo hi give : Nat) :=
  (∃ t, lo ≤ t ∧ t ≤ hi ∧ give < t) ∧
  (∃ t, lo ≤ t ∧ t ≤ hi ∧ t < give)

theorem unresolved (lo hi give : Nat) :
    bothPossible lo hi give ↔ lo < give ∧ give < hi := by
  constructor
  · rintro ⟨⟨a,_,ha,ga⟩,⟨b,hb,_,bg⟩⟩
    omega
  · intro h
    exact ⟨⟨hi,by omega,by omega,h.2⟩,⟨lo,by omega,by omega,h.1⟩⟩

/- SOURCE: :3. "After the holiday" includes all thirty
following days. Do not assume the converse. -/
def includes (asker teacher : Person) (rule : Nat → Prop) :=
  asker = «rabbi-chiyya» ∧ teacher = rabi ∧ ∀ n, 1 ≤ n → n ≤ 30 → rule n

theorem warranted_days (n : Nat) (pos : 1 ≤ n) :
    (∀ rule, includes «rabbi-chiyya» rabi rule → rule n) ↔ n ≤ 30 := by
  constructor
  · exact fun h => h (fun t => t ≤ 30) ⟨rfl,rfl,fun _ _ a => a⟩
  · exact fun a rule h => h.2.2 n pos a

theorem later_days (n : Nat) (late : 30 < n) :
    ∃ a b, includes «rabbi-chiyya» rabi a ∧ includes «rabbi-chiyya» rabi b ∧
      a n ∧ ¬ b n := by
  exact ⟨fun t => t ≤ n, fun t => t ≤ 30, ⟨rfl,rfl,fun _ _ _ => by omega⟩,
    ⟨rfl,rfl,fun _ _ a => a⟩,Nat.le_refl _,Nat.not_le.mpr late⟩

end Talmud.DeliveryWindow
