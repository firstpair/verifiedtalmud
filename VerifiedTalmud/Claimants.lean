import VerifiedTalmud.Catalog

namespace Talmud.Claimants
open Catalog

/- SOURCE: Yevamot 118b:1–9. Five competing claims to one amount.
The named baraita distinguishes ordinary betrothal from betrothal by
intercourse, and purchase from theft. The contrasting scope of dispute
for the anonymous teacher is inferred in the discussion.
MODELING: record which cases are disputed, without filling in an
anonymous teacher's settlements in the undisputed cases. -/
inductive Case where
  | ordinary | byIntercourse | purchase | theft
  deriving DecidableEq
open Case

def contested (account : Option Person) (c : Case) : Prop :=
  (account = none ∧ (c = ordinary ∨ c = purchase)) ∨
  (account = some «rabbi-shimon-b-elazar» ∧ (c = byIntercourse ∨ c = theft))

def fits (account : Option Person) (marriage money : Case) : Prop :=
  contested account marriage ∧ contested account money

theorem opposite_scopes (c : Case) :
    contested (some «rabbi-shimon-b-elazar») c ↔ ¬ contested none c := by
  cases c <;> unfold contested <;> decide

theorem literal_mismatch :
    ¬ fits none ordinary theft ∧ ¬ fits (some «rabbi-shimon-b-elazar») ordinary theft := by
  unfold fits contested
  decide

theorem repair (account : Option Person) (c : Case)
    (marriage : c = ordinary ∨ c = byIntercourse) :
    fits account c theft ↔
      account = some «rabbi-shimon-b-elazar» ∧ c = byIntercourse := by
  rcases marriage with rfl | rfl <;> simp [fits, contested] <;> grind

theorem alternative_pair (m p : Case)
    (marriage : m = ordinary ∨ m = byIntercourse) (money : p = purchase ∨ p = theft) :
    (fits none m p ↔ m = ordinary ∧ p = purchase) ∧
    (fits (some «rabbi-shimon-b-elazar») m p ↔ m = byIntercourse ∧ p = theft) := by
  rcases marriage with rfl | rfl <;> rcases money with rfl | rfl <;>
    unfold fits contested <;> decide

/- SOURCE: 118b:1–2,4–5. In the two betrothal cases everyone gets
a bill of divorce under both opinions. Only payments are compared
in the baraita. One deposit is a disputed fund, with no distribution
to any particular claimant assumed. -/
inductive Remedy where | deposit | payEach
  deriving DecidableEq
open Remedy

def ruling (reporter judge : Person) (c : Case) (r : Remedy) : Prop :=
  reporter = «rabbi-shimon-b-elazar» ∧
  ((judge = Person.tarfon ∧ r = deposit) ∨
   (judge = Person.akiva ∧
     r = if c = byIntercourse ∨ c = theft then payEach else deposit))

def cost (amount : Nat) : Remedy → Nat
  | deposit => amount
  | payEach => 5 * amount

theorem remedies_diverge (c : Case) (x y : Remedy)
    (t : ruling «rabbi-shimon-b-elazar» Person.tarfon c x)
    (a : ruling «rabbi-shimon-b-elazar» Person.akiva c y) :
    x ≠ y ↔ contested (some «rabbi-shimon-b-elazar») c := by
  cases c <;> cases x <;> cases y <;> unfold ruling at t a <;>
    unfold contested <;> revert a t <;> decide

theorem extra_cost (c : Case) (amount : Nat) (x y : Remedy)
    (h : contested (some «rabbi-shimon-b-elazar») c)
    (t : ruling «rabbi-shimon-b-elazar» Person.tarfon c x)
    (a : ruling «rabbi-shimon-b-elazar» Person.akiva c y) :
    cost amount y = cost amount x + 4 * amount := by
  have ne : Person.tarfon ≠ Person.akiva := by decide
  simp [ruling, ne] at t
  have diff := (remedies_diverge c x y (by simp [ruling, t]) a).mpr h
  cases y <;> simp [t, cost] at diff ⊢
  omega

/- MODELING: compare unconditional direct payments to all five possible
owners. This does not require Tarfon to divide or distribute the fund. -/
def total (paid : Fin 5 → Nat) := paid 0 + paid 1 + paid 2 + paid 3 + paid 4

def covers (amount : Nat) (paid : Fin 5 → Nat) := ∀ i, amount ≤ paid i

theorem guaranteed_budget (amount budget : Nat) :
    (∃ paid, covers amount paid ∧ total paid ≤ budget) ↔ cost amount payEach ≤ budget := by
  constructor
  · rintro ⟨p, h, lim⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    unfold total at lim
    simp only [cost]
    omega
  · intro h
    exact ⟨fun _ => amount, fun _ => Nat.le_refl _, by simp [cost, total] at *; omega⟩

theorem deposit_limit (amount : Nat) (positive : 0 < amount) (r : Remedy)
    (h : ruling «rabbi-shimon-b-elazar» Person.tarfon theft r) :
    ¬ ∃ paid, covers amount paid ∧ total paid ≤ cost amount r := by
  have ne : Person.tarfon ≠ Person.akiva := by decide
  simp [ruling, ne] at h
  rw [guaranteed_budget, h]
  simp only [cost]
  omega

/- SOURCE: 122a:11–12. Nehemiah reports a tradition from the Elder
through Akiva to Gamliel of Yavneh. Distinguish the chain of transmission
from the comparison of authorities and from the number of witnesses
to a particular event. This list tracks only this exchange. -/
def chain (origin informant envoy listener : Person) : Prop :=
  origin = «rabban-gamliel-hazaken-(i)» ∧ informant = «nechamiah-of-beit-deli» ∧
  envoy = Person.akiva ∧ listener = Person.gamliel

def grounds (prior origin : Person) (n : Nat) : List Person :=
  if n = 1 then [prior, origin] else []

theorem distinct_roles :
    chain «rabban-gamliel-hazaken-(i)» «nechamiah-of-beit-deli» Person.akiva Person.gamliel ∧
    [«rabban-gamliel-hazaken-(i)», «nechamiah-of-beit-deli», Person.akiva,
      Person.gamliel, «rabbi-yehudah-b-bava»].Nodup := by
  unfold chain
  decide

theorem corroboration (origin p : Person) (n : Nat)
    (h : chain origin «nechamiah-of-beit-deli» Person.akiva Person.gamliel) :
    p ∈ grounds «rabbi-yehudah-b-bava» origin n ↔
      n = 1 ∧ (p = «rabbi-yehudah-b-bava» ∨ p = «rabban-gamliel-hazaken-(i)») := by
  by_cases hn : n = 1 <;> simp [grounds, hn, h.1]

/- SOURCE: 122a:13–15. The Gemara places the restrictive statement
before the practice became established and the inference from the
baraita afterwards. Model a woman's uncorroborated report, separating
the specific excluded witnesses from the general class. -/
def credits (judge : Person) (established excluded : Bool) : Prop :=
  judge = Person.akiva ∧ established = true ∧ excluded = false

def inference (reporter judge : Person) (phase : Bool) : Prop :=
  reporter = «rabbi-shimon-b-elazar» ∧ credits judge phase false ∧ ¬ credits judge phase true

theorem chronological_resolution (mishna baraita : Bool) :
    (¬ credits Person.akiva mishna false ∧
      inference «rabbi-shimon-b-elazar» Person.akiva baraita) ↔
      mishna = false ∧ baraita = true := by
  cases mishna <;> cases baraita <;> unfold inference credits <;> decide

end Talmud.Claimants
