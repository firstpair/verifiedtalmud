import VerifiedTalmud.Catalog

namespace Talmud.TwoHarvests
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:1:8–10,17–18.
MODELING: Hillel’s two reconciliations. Count available days by crop, not two additive eating obligations. Treat the new window as a suffix of the old one only for the explicit offset calculation. The final comparison concerns only the logical partitions proposed in the later discussion. The direction of each partition is left open. -/

def pureCase (reader : Person) (fact declaration : Prop) :=
  reader = «hillel» ∧ fact ∧ declaration

theorem omission (a b : Prop) :
    (a ∨ b) ∧ ¬ pureCase «hillel» a b ↔ (a ∧ ¬ b) ∨ (b ∧ ¬ a) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [pureCase,ha,hb]

def windows (reader : Person) (start offset finish : Nat) :=
  reader = «hillel» ∧ start + 7 = finish ∧ start+offset+6 = finish

theorem lag (s k t : Nat) :
    windows «hillel» s k t ↔ t = s + 7 ∧ k = 1 := by
  simp only [windows,true_and]
  omega

theorem soleDay {s k t} (h : windows «hillel» s k t) (d : Nat) :
    (s ≤ d ∧ d < t ∧ ¬ (s+k ≤ d ∧ d < t)) ↔ d = s := by
  rw [lag] at h
  omega


def distinction (via source : Person) (property : Nat → Prop) (x y : Nat) :=
  via = «rabbi-shimon-b-lakish» ∧ source = «rebbi-sobaya» ∧
    ¬ (property x ↔ property y)

theorem swapLabels (p : Nat → Prop) (x y : Nat) :
    distinction «rabbi-shimon-b-lakish» «rebbi-sobaya» p x y ↔
    distinction «rabbi-shimon-b-lakish» «rebbi-sobaya» (fun i => ¬ p i) x y := by
  by_cases a : p x <;> by_cases b : p y <;> simp [distinction,a,b]

theorem differentCriteria :
    ∃ p q : Nat → Prop,
      distinction «rabbi-shimon-b-lakish» «rebbi-sobaya» p 0 1 ∧
      (q 0 ↔ q 1) := by
  exact ⟨fun i => i = 0,fun _ => True,by simp [distinction]⟩

end Talmud.TwoHarvests
