import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 12b:3–7 and 13a:2–8.
MODEL: Use the passage's whole-year arithmetic, not external chronology.
Caleb's ages constrain conquest alone. The duration of division needs an
extra premise. The Second Temple calculation is independent.
-/

namespace Talmud.CalebYears
open Catalog

def ages (witness sender : Person) (mission crossing allotment : Nat) : Prop :=
  witness = «caleb» ∧ sender = «moses» ∧ mission = 40 ∧ allotment = 85 ∧
  crossing + 2 = mission + 40

theorem jordan (m c a : Nat) (h : ages «caleb» «moses» m c a) :
    c = 78 ∧ c - m = 38 := by
  unfold ages at h
  omega

theorem conquest (m c a : Nat) (h : ages «caleb» «moses» m c a) :
    a - c = 7 ∧ (c - m) + (a - c) = 45 := by
  unfold ages at h
  omega

/-- Count seventeen fifty-year blocks from entry to the city's fall.
    Delay the beginning of the count and place the vision fourteen years later. -/
def jubilee (prophet : Person) (delay : Nat) : Prop :=
  prophet = «ezekiel» ∧ delay ≤ 17 * 50 ∧ (17 * 50 - delay + 14) % 50 = 0

theorem phase (d : Nat) (hd : d ≤ 850) :
    jubilee «ezekiel» d ↔ d % 50 = 14 := by
  simp only [jubilee, true_and]
  omega

theorem delayRequired (d : Nat) (h : jubilee «ezekiel» d) :
    14 ≤ d ∧ d ≠ 0 := by
  unfold jubilee at h
  omega

theorem division (m c a years : Nat) (h : ages «caleb» «moses» m c a)
    (bound : a - c + years < 50) :
    jubilee «ezekiel» (a - c + years) ↔ years = 7 := by
  have e := (conquest _ _ _ h).1
  rw [phase _ (by omega)]
  omega

theorem symmetry (m c a years : Nat) (h : ages «caleb» «moses» m c a)
    (he : years = a - c) :
    a - c + years = 14 ∧ jubilee «ezekiel» (a - c + years) := by
  have e := (conquest _ _ _ h).1
  rw [phase _ (by omega)]
  omega

theorem phaseAlone : jubilee «ezekiel» (7 + 7) ∧ jubilee «ezekiel» (7 + 57) := by
  unfold jubilee
  decide

/-- The regnal years cited for the work and Ezra's arrival. -/
def regnal (king entrant : Person) (start finish arrival : Nat) : Prop :=
  king = «darius» ∧ entrant = «ezra» ∧ start = 2 ∧ finish = 6 ∧ arrival = finish + 1

theorem inclusiveYears (s f a : Nat) (h : regnal «darius» «ezra» s f a) :
    f - s + 1 = 5 ∧ a - s + 1 = 6 ∧ a - s = 5 := by
  unfold regnal at h
  omega

def reckoning (teacher : Person) (excluded counted : Nat) : Prop :=
  teacher = «rav-ashi» ∧ excluded + counted = 420

theorem ashianCount (s f a y : Nat) (h : regnal «darius» «ezra» s f a)
    (k : reckoning «rav-ashi» (a - s + 1) y) :
    y = 414 ∧ y / 50 = 8 ∧ y % 50 = 2 * 7 := by
  have t := inclusiveYears _ _ _ h
  unfold reckoning at k
  omega

theorem uniqueOffset (skip y : Nat) (hs : skip < 7) (h : reckoning «rav-ashi» skip y) :
    (y % 50) % 7 = 0 ↔ skip = 6 := by
  unfold reckoning at h
  have : y / 50 = 8 := by omega
  omega

end Talmud.CalebYears
