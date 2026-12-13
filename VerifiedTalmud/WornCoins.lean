import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 51b:11, 52a:1–14 and 52b:5–9.
MODEL: A sela has 96 issar, one pundeyon two issar. The threshold
indicates reaching or passing the boundary, without assigning a remedy.
Separate this from denomination after wear and from the time of return.
-/

namespace Talmud.WornCoins
open Catalog

/-- k is the number of subdivisions per issar. -/
def threshold (teacher : Person) (k loss : Nat) : Prop :=
  (teacher = «rabbi-meir» ∧ 24*loss ≥ 96*k) ∨
  (teacher = «rabbi-yehudah-b-ilai» ∧ 12*loss ≥ 96*k) ∨
  (teacher = «shimon-bar-yochai» ∧ 6*loss ≥ 96*k)

theorem thresholds (k n : Nat) :
    (threshold «rabbi-meir» k n ↔ 4*k ≤ n) ∧
    (threshold «rabbi-yehudah-b-ilai» k n ↔ 8*k ≤ n) ∧
    (threshold «shimon-bar-yochai» k n ↔ 16*k ≤ n) := by
  simp [threshold, «rabbi-meir», «rabbi-yehudah-b-ilai», «shimon-bar-yochai»]
  omega

theorem dissent (k n : Nat) :
    (threshold «rabbi-meir» k n ∧ ¬ threshold «shimon-bar-yochai» k n) ↔
      4*k ≤ n ∧ n < 16*k := by
  have t := thresholds k n
  rw [t.1,t.2.2]
  omega

theorem ordering (k n : Nat) :
    (threshold «shimon-bar-yochai» k n → threshold «rabbi-yehudah-b-ilai» k n) ∧
    (threshold «rabbi-yehudah-b-ilai» k n → threshold «rabbi-meir» k n) := by
  have t := thresholds k n
  rw [t.1,t.2.1,t.2.2]
  omega

theorem onlySixth (sage : Person) (k : Nat) (h : k > 0)
    (named : sage = «rabbi-meir» ∨ sage = «rabbi-yehudah-b-ilai» ∨
      sage = «shimon-bar-yochai») :
    (∀ n, n ≤ 96*k → (threshold sage k n ↔ 6*n ≥ 96*k)) ↔
    sage = «shimon-bar-yochai» := by
  constructor
  · intro same
    have hh := same (8*k) (by omega)
    rcases named with rfl | rfl | rfl
    · rw [(thresholds _ _).1] at hh
      omega
    · rw [(thresholds _ _).2.1] at hh
      omega
    · rfl
  · rintro rfl n _
    rw [(thresholds _ _).2.2]
    omega

def accepted (reader : Person) (limit loss : Nat) : Prop :=
  reader = «rav-pappa» ∧ loss < limit

theorem preciseBoundary (bound loss : Nat) :
    (accepted «rav-pappa» bound loss ∧ ¬ accepted «rav-pappa» bound (loss+1)) ↔
    loss + 1 = bound := by
  simp [accepted]
  omega

/-- Compare “a quarter of a shekel” with “a quarter of a dinar”. -/
def rova (reader : Person) (dinar coin : Nat) : Prop :=
  reader = «abaye» ∧ 4*coin = 2*dinar

theorem sameFraction (d c : Nat) (hd : 0 < d) (h : rova «abaye» d c) :
    2*c = d ∧ 4*c ≠ d ∧ 4*c + 2*d = 4*d := by
  unfold rova at h
  omega

/-- Keep only the two origins explicitly contrasted in 52a:13. -/
def mayKeep (teacher : Person) (original now : Nat) : Prop :=
  teacher = «rabbi-ammi» ∧ 2*now = original

theorem originRequired (d : Nat) (hd : 0 < d) (rule : Nat → Prop) :
    ¬ ((mayKeep «rabbi-ammi» (2*d) d ↔ rule d) ∧
       (mayKeep «rabbi-ammi» (4*d) d ↔ rule d)) := by
  rintro ⟨h,g⟩
  have k := g.mpr (h.mp ⟨rfl,rfl⟩)
  unfold mayKeep at k
  omega

theorem finerGrid (k bound : Nat) (h : 1 < k) :
    ∃ n, bound < n ∧ n < bound + k := by
  exact ⟨bound+1, by omega⟩

/-- The money changer and market deadlines are external time parameters. -/
def timely (teacher : Person) (city : Bool) (expert market t : Nat) : Prop :=
  teacher = «rava» ∧ t ≤ (if city then expert else market)

theorem differentWindows (expert market t : Nat) :
    (timely «rava» false expert market t ∧ ¬ timely «rava» true expert market t) ↔
    expert < t ∧ t ≤ market := by
  simp [timely]
  omega

def courtesy (teacher : Person) (recognized : Bool) (limit t : Nat) : Prop :=
  teacher = «rav-chisda» ∧ recognized = true ∧ limit < t

theorem lateAcceptance (city known : Bool) (expert market t : Nat)
    (h : max expert market < t) :
    ¬ timely «rava» city expert market t ∧
    (courtesy «rav-chisda» known (if city then expert else market) t ↔ known = true) := by
  cases city <;> simp [timely, courtesy] <;> omega

end Talmud.WornCoins
