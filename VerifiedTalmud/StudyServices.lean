import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 3:6:2–3. Under the study vow, small personal services are
permitted. Yonatan adds shopping. The anonymous reconciliation invokes
the parent and explicitly groups a prominent man with a woman.
MODELING: represent only express permission. Silence is not a prohibition.
An unknown parameter assigns the broader statement to one of the groups.
-/

namespace Talmud.StudyServices
open Catalog

inductive Service where | water | lamp | market
open Service

def licensed (speaker : Person) (s : Service) :=
  ((speaker = «rabbi-yose-b-chalafta» ∨ speaker = «rabbi-yonatan») ∧ s ≠ market) ∨
  (speaker = «rabbi-yonatan» ∧ s = market)

theorem addedService (s : Service) :
    (licensed «rabbi-yonatan» s ∧ ¬licensed «rabbi-yose-b-chalafta» s) ↔
      s = market := by
  cases s <;> simp [licensed, «rabbi-yonatan», «rabbi-yose-b-chalafta»]

def consistent (speaker : Person) (permit : Service → Prop) :=
  ∀ s, licensed speaker s → permit s

theorem noContradiction (permit : Service → Prop)
    (h : consistent «rabbi-yonatan» permit) :
    consistent «rabbi-yose-b-chalafta» permit := by
  intro s hs
  apply h
  simp [licensed, «rabbi-yonatan», «rabbi-yose-b-chalafta»] at hs
  exact Or.inl ⟨Or.inr rfl, hs⟩

theorem silence (shop : Prop) :
    ∃ p, consistent «rabbi-yose-b-chalafta» p ∧ (p market ↔ shop) := by
  refine ⟨fun s => s ≠ market ∨ shop, ?_, by simp⟩
  intro s hs
  simp [licensed, «rabbi-yonatan», «rabbi-yose-b-chalafta»] at hs
  exact Or.inl hs

inductive Parent where | ordinaryMan | prominentMan | woman
  deriving DecidableEq
open Parent

def group (p : Parent) : Bool := decide (p ≠ ordinaryMan)

def reconciliation (broader : Bool) (p : Parent) (s : Service) :=
  licensed (if group p = broader then «rabbi-yonatan» else «rabbi-yose-b-chalafta») s

theorem sameGroup (broader : Bool) (s : Service) :
    reconciliation broader prominentMan s ↔ reconciliation broader woman s := by
  rfl

theorem identifiesGroup (b : Bool) (p q : Parent) :
    (∀ s, reconciliation b p s ↔ reconciliation b q s) ↔ group p = group q := by
  constructor
  · intro all
    have m := all market
    cases b <;> cases p <;> cases q <;>
      simp [reconciliation, group, licensed, «rabbi-yonatan», «rabbi-yose-b-chalafta»] at *
  · intro h s
    unfold reconciliation
    rw [h]

def report (transmitter : Person) (asked answered : Prop) :=
  (transmitter = «rabbi-yonah» ∧ ¬asked ∧ ¬answered) ∨
  (transmitter = «rabbi-yose-b-zevida» ∧ asked ∧ ¬answered)

theorem noAnswerInsufficient :
    ¬∃ inferAsked : Prop → Prop, ∀ q a,
      (report «rabbi-yonah» q a ∨ report «rabbi-yose-b-zevida» q a) →
      (inferAsked a ↔ q) := by
  rintro ⟨f,h⟩
  have no := h False False (Or.inl (Or.inl ⟨rfl, id, id⟩))
  have yes := h True False (Or.inr (Or.inr ⟨rfl, trivial, id⟩))
  exact no.mp (yes.mpr trivial)

end Talmud.StudyServices
