import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 2:8:6–9.
MODEL: A majority is strictly more than half. Nonacceptance removes
the obstacle considered here, not every possible obstacle. Treat
Daniel's authorship as a premise in the passage's question.
-/

namespace Talmud.OilDecree
open Catalog

def reportedCount (reader : Person) (otherPermits : Nat) : Nat :=
  if reader = «rabbi-yudan» then 2 + otherPermits else 3 + otherPermits

theorem pivotalDispute (k : Nat) :
    (reportedCount «rabbi-yudan» k < 3 ∧ 3 ≤ 3 + k) ↔ k = 0 := by
  simp [reportedCount]
  omega

/-- A speaker may transmit a decision while declining to endorse it. -/
def testimony (reporter : Person) (court permits : Prop) : Prop :=
  reporter = «simlai-the-southerner» ∧ court ∧ ¬ permits

theorem noCollapse (c p : Prop) (h : testimony «simlai-the-southerner» c p) :
    ¬ (c ↔ p) := by
  exact fun e => h.2.2 (e.mp h.2.1)

def blocked (reader issuer : Person) (n accepted : Nat) (wiser larger : Prop) : Prop :=
  reader = «rabbi-yochanan-b-napacha» ∧ issuer = «daniel» ∧
    2*accepted > n ∧ ¬ (wiser ∧ larger)

theorem nonacceptance (n a : Nat) :
    (∀ w l, ¬ blocked «rabbi-yochanan-b-napacha» «daniel» n a w l) ↔ a ≤ n/2 := by
  constructor
  · intro h
    have e := h False False
    simp [blocked] at e
    omega
  · intro h _ _ k
    have := k.2.2.1
    omega

theorem noTradeoff (n a : Nat) (h : n/2 < a) :
    blocked «rabbi-yochanan-b-napacha» «daniel» n a True False ∧
    blocked «rabbi-yochanan-b-napacha» «daniel» n a False True := by
  simp [blocked]
  omega

theorem unknownRange (n confirmed unknown : Nat) (h : confirmed ≤ n) :
    (∃ a, confirmed ≤ a ∧ a ≤ n ∧ a ≤ confirmed + unknown ∧
      blocked «rabbi-yochanan-b-napacha» «daniel» n a False False) ↔
    0 < n ∧ n/2 < confirmed + unknown := by
  constructor
  · rintro ⟨_,_,_,_,⟨_,_,_,_⟩⟩
    omega
  · intro e
    exact ⟨min n (confirmed + unknown), by omega, by omega, by omega,rfl,rfl,by omega,by simp⟩

theorem missingEvidence (n : Nat) (hn : 0 < n) :
    ∃ a, a ≤ n/2 ∧ a+1 ≤ n ∧
      ¬ blocked «rabbi-yochanan-b-napacha» «daniel» n a False False ∧
      blocked «rabbi-yochanan-b-napacha» «daniel» n (a+1) False False := by
  refine ⟨n/2,?_⟩
  simp [blocked]
  omega

theorem unavoidable (n a : Nat) (w l : Prop) (h : ¬ (w ∧ l))
    (e : ¬ blocked «rabbi-yochanan-b-napacha» «daniel» n a w l) :
    2*(n-a) ≥ n := by
  simp [blocked,h] at e
  omega

end Talmud.OilDecree
