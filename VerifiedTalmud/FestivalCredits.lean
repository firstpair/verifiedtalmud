import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 19a:7–9, 24b:7–11.
MODEL: One prior day of mourning. Distinguish interruption of the seven
from credit toward thirty. Credits are applied after the indicated festival
sequence. No intervening cancellations or new festivals are assumed.
-/

namespace Talmud.FestivalCredits
open Catalog

/-- Discrete balances for one prior day and one day treated like Shabbat. -/
def firstWeek (teacher : Person) (more : Nat) : Prop :=
  teacher = «rabbi-eliezer-b-hyrcanus» ∧ 1 + 1 + more ≥ 7

theorem notInterrupted (more : Nat) :
    firstWeek «rabbi-eliezer-b-hyrcanus» more ↔ 5 ≤ more := by
  simp [firstWeek]
  omega

/-- Seven credited before the festival and seven per independent
    festival unit. Use only for the reported examples. -/
def balance (units afterDays : Nat) : Nat := 30 - (7 + 7*units + afterDays)

def report (speaker : Person) (units : Nat) : Prop :=
  (speaker = «rabbi-yitzhak-nappaha» ∧ units = 1) ∨
  (speaker = «rav-aviya-the-elder» ∧ units = 1) ∨
  (speaker = «ravina-(i)» ∧ units = 2)

theorem matchingSchedules (s r d : Nat) (hs : report «rabbi-yitzhak-nappaha» s)
    (hr : report «rav-aviya-the-elder» r) :
    balance s d = balance r d ∧ (balance r d = 0 ↔ d ≥ 16) := by
  simp [report, «rabbi-yitzhak-nappaha», «rav-aviya-the-elder», «ravina-(i)»] at hs hr
  unfold balance
  omega

theorem extraUnit (s r d : Nat) (hs : report «ravina-(i)» s)
    (hr : report «rav-aviya-the-elder» r) :
    balance s d = balance r (d+7) ∧ (balance s d = 0 ↔ d ≥ 9) := by
  simp [report, «rabbi-yitzhak-nappaha», «rav-aviya-the-elder», «ravina-(i)»] at hs hr
  unfold balance
  omega

theorem distinguishingWindow (s r d : Nat) (hs : report «ravina-(i)» s)
    (hr : report «rav-aviya-the-elder» r) :
    (balance s d = 0 ∧ 0 < balance r d) ↔ 9 ≤ d ∧ d ≤ 15 := by
  have h := (extraUnit s r d hs hr).2
  have e := (matchingSchedules 1 r d (Or.inl ⟨rfl,rfl⟩) hr).2
  omega

theorem identifyReport (speaker : Person) (u : Nat) (h : report speaker u) :
    (balance u 0 = 9 ↔ speaker = «ravina-(i)») ∧
    (balance u 0 = 16 ↔ speaker = «rav-aviya-the-elder» ∨
      speaker = «rabbi-yitzhak-nappaha») := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

def redress (transmitter source : Person) (day : Nat) : Prop :=
  transmitter = «rabbi-elazar-b-pedat» ∧ source = «rabbi-oshaya» ∧
  1 ≤ day ∧ day ≤ 7

theorem remainingOpportunities (k : Nat) :
    redress «rabbi-elazar-b-pedat» «rabbi-oshaya» (k+1) ↔ k ≤ 6 := by
  simp [redress]

/-- Model the strength of the reply, not Ravina's unreported commitments. -/
def answer (asker speaker authority : Person) (premise : Prop) (credit : Nat) : Prop :=
  asker = «rav-haviva-from-sura» ∧ speaker = «ravina-(i)» ∧
  authority = «rabban-gamliel» ∧ (premise → credit = 14)

theorem conditionalBalance (p : Prop) (c : Nat) (hp : p)
    (h : answer «rav-haviva-from-sura» «ravina-(i)» «rabban-gamliel» p c) :
    30 - c = 16 := by
  have := h.2.2.2 hp
  omega

theorem noUnconditionalRuling (p : Prop) :
    (∀ c, answer «rav-haviva-from-sura» «ravina-(i)» «rabban-gamliel» p c →
      c = 14) ↔ p := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have := h 2 ⟨rfl,rfl,rfl,fun hp => False.elim (hn hp)⟩
    omega
  · exact fun hp _ h => h.2.2.2 hp

end Talmud.FestivalCredits
