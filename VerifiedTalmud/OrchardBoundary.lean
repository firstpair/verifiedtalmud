import VerifiedTalmud.Catalog

namespace Talmud.OrchardBoundary
open Catalog

/- SOURCE: Jerusalem Sheviit 1:1:1–7.
MODELING: The key rabbi-yonatan records the unqualified name in
the Hebrew of 1:1:5. The English witness reads Johanan. The earlier
report in 1:1:3 explicitly has Yohanan. Use discrete instants and
a half-open sabbatical year. Isolate the two cross-boundary examples
of the original interpretation from the later permission to plow.
These predicates are not an exhaustive account of prohibited work. -/

structure Cycle where
  start : Nat
  stop : Nat
  valid : start < stop

def inside (y : Cycle) (t : Nat) := y.start ≤ t ∧ t < y.stop

def earlier (via source : Person) (y : Cycle) (p h : Nat) :=
  via = «rav-aha» ∧ source = «rabbi-yonatan» ∧
    ((p < y.start ∧ inside y h) ∨ (inside y p ∧ y.stop ≤ h))

def later (via source : Person) (y : Cycle) (p : Nat) :=
  via = «rav-aha» ∧ source = «rabbi-yonatan» ∧ p < y.start

theorem oneEndpoint (y : Cycle) (p h : Nat) (order : p ≤ h) :
    earlier «rav-aha» «rabbi-yonatan» y p h ↔
      (inside y p ↔ ¬ inside y h) := by
  simp [earlier,inside]
  omega

theorem preciseDispute (y : Cycle) (p h : Nat) :
    (earlier «rav-aha» «rabbi-yonatan» y p h ∧ later «rav-aha» «rabbi-yonatan» y p) ↔
      p < y.start ∧ inside y h := by
  simp [earlier,later,inside]
  omega

theorem longInterval (y : Cycle) (p h : Nat) (early : p < y.start) (late : y.stop ≤ h) :
    ¬ earlier «rav-aha» «rabbi-yonatan» y p h := by
  simp [earlier,inside]
  omega

theorem lostInformation (y : Cycle) (p : Nat)
    (h : later «rav-aha» «rabbi-yonatan» y p) :
    ¬ ∃ rule : Prop, ∀ harvest, p ≤ harvest →
      (rule ↔ earlier «rav-aha» «rabbi-yonatan» y p harvest) := by
  rintro ⟨_,k⟩
  have e := h.2.2
  have u := (k y.start (Nat.le_of_lt e)).mpr
    ⟨rfl,rfl,.inl ⟨e,Nat.le_refl _,y.valid⟩⟩
  exact longInterval y p y.stop e (Nat.le_refl _)
    ((k y.stop (by have := y.valid; omega)).mp u)

def release (reporter authority court : Person) (cutoff t : Nat) :=
  reporter = «rebbi-crispus» ∧ authority = «rabbi-yochanan-b-napacha» ∧
    court = «rabban-gamliel» ∧ t < cutoff

theorem extendedWindow (cutoff : Nat) (y : Cycle) :
    (∃ t, release «rebbi-crispus» «rabbi-yochanan-b-napacha» «rabban-gamliel» y.start t ∧
      cutoff ≤ t) ↔ cutoff < y.start := by
  constructor
  · rintro ⟨_,h,g⟩
    exact Nat.lt_of_le_of_lt g h.2.2.2
  · exact fun h => ⟨cutoff,⟨rfl,rfl,rfl,h⟩,Nat.le_refl _⟩

theorem nearAgreement (benefitEnd festival : Nat) :
    (∀ t, t < benefitEnd ↔ t < festival) ↔ benefitEnd = festival := by
  constructor
  · intro h
    have := h benefitEnd
    have := h festival
    omega
  · rintro rfl _
    rfl

theorem drySeason (benefitEnd festival : Nat) :
    (∃ t, t < festival ∧ ¬ t < benefitEnd) ↔ benefitEnd < festival := by
  constructor
  · rintro ⟨_,h⟩
    omega
  · exact fun h => ⟨benefitEnd,h,Nat.lt_irrefl _⟩

def historical (speaker : Person) (recurs informs : Prop) :=
  speaker = «rabbi-yonah» ∧ ¬ recurs ∧ informs

theorem recurrenceFails (again useful : Prop) (h : historical «rabbi-yonah» again useful) :
    ¬ ∀ r u : Prop, u → r := by
  exact fun k => h.2.1 (k again useful h.2.2)

end Talmud.OrchardBoundary
