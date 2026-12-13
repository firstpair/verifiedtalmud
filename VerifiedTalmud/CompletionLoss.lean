import VerifiedTalmud.Catalog
/-! Nazir 6a:7–6b:4. DISPUTE: the loss on the final day. Keep
the proposed binary explanation separate from Resh Lakish's reading.
MODEL: the rule for other explicit lengths is an extrapolation from
the stated hundred-day example. No offerings are counted here. -/
namespace Talmud.CompletionLoss
open Catalog

def report (p : Person) (explicit : Bool) (loss : Nat) :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ loss = if explicit then 30 else 7

def binary (credited : Bool) (days : Nat) := if credited then 7 else days
def onLast (via p : Person) (loss : Nat) :=
  via = «rabbi-shimon-b-lakish» ∧ p = «rabbi-eliezer-b-hyrcanus» ∧ loss = 30

theorem short (b : Bool) : report «rabbi-eliezer-b-hyrcanus» false (binary b 30) ↔ b = true := by
  cases b <;> simp [report,binary]

theorem long (b : Bool) : ¬ report «rabbi-eliezer-b-hyrcanus» true (binary b 100) := by
  cases b <;> simp [report,binary]

theorem impossible : ¬ ∃ a b, report «rabbi-eliezer-b-hyrcanus» false (binary a 30) ∧
    report «rabbi-eliezer-b-hyrcanus» true (binary b 100) := by
  rintro ⟨_,b,_,h⟩; exact long b h

theorem model (n : Nat) : onLast «rabbi-shimon-b-lakish» «rabbi-eliezer-b-hyrcanus» n ↔ report «rabbi-eliezer-b-hyrcanus» true n := by
  simp [report,onLast]

theorem invisible (d : Nat) :
    (∃ b, onLast «rabbi-shimon-b-lakish» «rabbi-eliezer-b-hyrcanus» (binary b d)) ↔ d = 30 := by
  simp [onLast,binary]

theorem strict (d n : Nat) (h : onLast «rabbi-shimon-b-lakish» «rabbi-eliezer-b-hyrcanus» n) :
    (binary true d < n ∧ n < binary false d) ↔ 30 < d := by
  simp [onLast] at h; simp [binary,h]

theorem day_hundred (n : Nat) (h : onLast «rabbi-shimon-b-lakish» «rabbi-eliezer-b-hyrcanus» n) :
    n-7 = 23 ∧ 100-n = 70 ∧ 100-n > n := by
  simp [onLast] at h; omega

-- Interpret day 30 as either after a twenty-nine-day term, or a
-- credited thirtieth day. Do not assign the latter answer to Bar Padda.
def completed (p : Person) (credit : Bool) (d : Nat) :=
  (p = «bar-padda» ∧ 29 < d) ∨ (p = «rav-matenah» ∧ (30 < d ∨ (d = 30 ∧ credit = true)))

theorem alternative (d : Nat) (b : Bool) :
    (completed «bar-padda» b d ∧ ¬ completed «rav-matenah» b d) ↔ d = 30 ∧ b = false := by
  cases b <;> simp [completed,«bar-padda»,«rav-matenah»] <;> omega

theorem indistinguishable (b : Bool) :
    (∀ d, completed «bar-padda» b d ↔ completed «rav-matenah» b d) ↔ b = true := by
  constructor
  · intro h; have a := h 30; simpa [completed,«bar-padda»,«rav-matenah»] using a
  · rintro rfl d; simp [completed,«bar-padda»,«rav-matenah»]; omega

end Talmud.CompletionLoss
