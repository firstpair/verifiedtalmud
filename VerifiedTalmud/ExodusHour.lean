import VerifiedTalmud.Catalog

namespace Talmud.ExodusHour
open Catalog

/- SOURCE: Jerusalem Pesachim 10:5:1,3. The schools dispute the
pre-meal stopping point. The House of Hillel questions waiting for
the hour of departure. Abunah bar Sehora raises an earlier mention
over the cup. Do not identify the schools with their founders.
MODELING: Compare only the chronology of mention with departure.
Events are linearly ordered markers, not historical times of day.
Treat the prior mention as a premise of Abunah's question. -/

structure Timeline where
  cup : Nat
  reading : Nat
  crow : Nat
  departure : Nat

def order (t : Timeline) :=
  t.cup < t.reading ∧ t.reading ≤ t.crow ∧ t.crow < t.departure

def test (event mention : Nat) := event ≤ mention

def objection (p : Person) (t : Timeline) (mentions : Nat → Prop) :=
  p = «rebbi-abunah-b-sehora» ∧ t.cup < t.reading ∧ mentions t.cup

def consistent (t : Timeline) (mentions : Nat → Prop) :=
  ∀ n, mentions n → test t.departure n

theorem waitingFails (t : Timeline) (h : order t) (n : Nat) (untilCrow : n ≤ t.crow) :
    ¬ test t.departure n := by
  unfold order at h
  unfold test
  omega

theorem cupDefeats (t : Timeline) (m : Nat → Prop)
    (c : objection «rebbi-abunah-b-sehora» t m) (h : order t) :
    ¬ consistent t m := by
  exact fun k => waitingFails t h t.cup (Nat.le_trans (Nat.le_of_lt h.1) h.2.1) (k t.cup c.2.2)

theorem stoppingEarlier (t : Timeline) (m n : Nat → Prop) (h : order t)
    (c : objection «rebbi-abunah-b-sehora» t m)
    (samePast : ∀ i, i < t.reading → (m i ↔ n i)) : ¬ consistent t n := by
  exact cupDefeats t n ⟨rfl,h.1,(samePast _ h.1).mp c.2.2⟩ h

theorem requiredChange (t : Timeline) (m n : Nat → Prop) (h : order t)
    (c : objection «rebbi-abunah-b-sehora» t m) (k : consistent t n) :
    ∃ i, i < t.reading ∧ m i ∧ ¬ n i := by
  exact ⟨t.cup,h.1,c.2.2,fun hn => cupDefeats t n ⟨rfl,h.1,hn⟩ h k⟩

theorem exactDelay (t : Timeline) (d : Nat) :
    test t.departure (t.reading + d) ↔ t.departure - t.reading ≤ d := by
  unfold test
  omega

-- A separate comparison of the presence of a closing formula.
def close (p : Person) (formula : Prop) :=
  (p = «rabbi-tarfon» ∧ ¬ formula) ∨ (p = Person.akiva ∧ formula)

theorem independentOfHour (s : Prop) :
    close Person.akiva s ↔ ¬ close «rabbi-tarfon» s := by
  simp [close, Person.akiva, «rabbi-tarfon»]

end Talmud.ExodusHour
