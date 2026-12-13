import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 17b:1, 18a:7–13 and 18b:7–12.
MODEL: Uncertain priority, no new evidence. Compare awards by value
in half-units so division is exact. Distinguish the initial preference
for the stronger twin from the retraction reported by Rabbi Ami.
-/

namespace Talmud.TwinAwards
open Catalog

def original (teacher : Person) (low high amount : Nat) : Prop :=
  low ≤ high ∧ ((teacher = «rabbi-tarfon» ∧ amount = 2*high) ∨
    (teacher = «rabbi-akiva» ∧ amount = 2*low))

theorem premium (l h t a : Nat) (ht : original «rabbi-tarfon» l h t)
    (ha : original «rabbi-akiva» l h a) :
    t-a = 2*(h-l) ∧ (t = a ↔ l = h) := by
  simp [original, «rabbi-tarfon», «rabbi-akiva»] at ht ha
  omega

def revised (reporter teacher : Person) (low high amount : Nat) : Prop :=
  reporter = «rabbi-ammi» ∧ teacher = «rabbi-tarfon» ∧ low ≤ high ∧ amount = low+high

theorem midpoint (l h t a r : Nat) (ht : original «rabbi-tarfon» l h t)
    (ha : original «rabbi-akiva» l h a)
    (hr : revised «rabbi-ammi» «rabbi-tarfon» l h r) :
    a ≤ r ∧ r ≤ t ∧ r-a = t-r ∧ r-a = h-l := by
  simp [original, revised, «rabbi-tarfon», «rabbi-akiva»] at ht ha hr
  omega

theorem retractNecessary (v : Nat) (h : v > 0) :
    ∀ whole, whole = 0 ∨ whole = 2*v →
      ¬ revised «rabbi-ammi» «rabbi-tarfon» 0 v whole := by
  intro w hw
  unfold revised
  omega

inductive Holding where | neutral | owner | priestInYard
  deriving DecidableEq

def share (sage : Person) (place : Holding) (value : Nat) : Nat :=
  if place = .neutral ∨ (place = .priestInYard ∧ sage = «rabbi-tarfon») then value else 0

theorem onlyYard (c : Holding) (v : Nat) :
    (share «rabbi-tarfon» c v ≠ share «rabbi-akiva» c v) ↔
    c = .priestInYard ∧ 0 < v := by
  cases c <;> simp [share, «rabbi-tarfon», «rabbi-akiva»] <;> omega

theorem contraryReading (v : Nat) (h : 0 < v) :
    share «rabbi-akiva» .neutral v = v ∧
    share «rabbi-akiva» .priestInYard v ≠ v ∧
    share «rabbi-akiva» .priestInYard v = share «rabbi-akiva» .owner v := by
  simp [share, «rabbi-tarfon», «rabbi-akiva»]
  omega

/-- A claimant can guarantee only what is due on either possible status. -/
def due (teacher : Person) (replacement first : Bool) (whole gifts : Nat) : Nat :=
  if first then
    if teacher = «rabbi-yose-b-chalafta» ∧ replacement then 0 else whole
  else gifts

def floorDue (teacher : Person) (replacement : Bool) (whole gifts : Nat) :=
  min (due teacher replacement true whole gifts) (due teacher replacement false whole gifts)

theorem guaranteed (x g : Nat) (hg : g ≤ x) (repl : Bool) :
    floorDue «rabbi-meir» repl x g = g := by
  simp [floorDue, due, «rabbi-meir», «rabbi-yose-b-chalafta»]
  omega

theorem giftDispute (x g : Nat) (hg : g ≤ x) (repl : Bool) :
    (floorDue «rabbi-meir» repl x g ≠ floorDue «rabbi-yose-b-chalafta» repl x g) ↔
    repl = true ∧ 0 < g := by
  rw [guaranteed _ _ hg]
  cases repl <;> simp [floorDue, due] <;> omega

end Talmud.TwinAwards
