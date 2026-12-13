import VerifiedTalmud.Catalog

namespace Talmud.Leaven
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Orlah 2:3:7. Compare the two reference
amounts without fixing the dilution needed to remove taste. -/

def enough (opinion : Option Person) (target : Nat → Nat) (groats lentils added : Nat) : Prop :=
  match opinion with
  | none => target (groats+lentils) ≤ added
  | some p => p = «rabbi-yishmael-b-yose» ∧ target groats ≤ added

theorem implication (f : Nat → Nat) (mono : ∀ a b, a ≤ b → f a ≤ f b)
    (g l a : Nat) (h : enough none f g l a) :
    enough (some «rabbi-yishmael-b-yose») f g l a := by
  exact ⟨rfl,Nat.le_trans (mono g (g+l) (Nat.le_add_right _ _)) h⟩

theorem difference_possible (f : Nat → Nat) (g l : Nat) :
    (∃ a, enough (some «rabbi-yishmael-b-yose») f g l a ∧ ¬ enough none f g l a) ↔
    f g < f (g+l) := by
  simp [enough]
  constructor
  · rintro ⟨a,h⟩
    omega
  · intro h
    exact ⟨f g,by omega⟩

/-! DISPUTE: 2:4:3. Distinguish the tannaitic contrast from the
question of which situations the Amoraim place in dispute. -/
def forbids (p : Person) (improves : Prop) : Prop :=
  p = «rabbi-meir» ∨ (p = «shimon-bar-yochai» ∧ improves)

theorem taste_difference (better : Prop) :
    (forbids «rabbi-meir» better ∧ ¬ forbids «shimon-bar-yochai» better) ↔ ¬ better := by
  simp [forbids,«rabbi-meir»,«shimon-bar-yochai»]

inductive Example where
  | goodThenBad | badThenGood | cistern
  deriving DecidableEq

def disputed (interpreter : Person) (e : Example) : Prop :=
  interpreter = «rabbi-yochanan-b-napacha» ∨
  (interpreter = «rabbi-shimon-b-lakish» ∧ e = .goodThenBad)

theorem distinguishing_examples (e : Example) :
    (disputed «rabbi-yochanan-b-napacha» e ∧ ¬ disputed «rabbi-shimon-b-lakish» e) ↔
    e = .badThenGood ∨ e = .cistern := by
  cases e <;> simp [disputed,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

def cisternReport (reporter interpreter : Person) : Prop :=
  reporter = «rebbi-yose-b-rebbu-abun» ∧ disputed interpreter .cistern

theorem infer_cistern (p : Person)
    (speaker : p = «rabbi-shimon-b-lakish» ∨ p = «rabbi-yochanan-b-napacha») :
    (cisternReport «rebbi-yose-b-rebbu-abun» p ↔ disputed p .badThenGood) ∧
    disputed p .goodThenBad := by
  rcases speaker with rfl|rfl <;> simp [cisternReport,disputed]

/-! 2:8:1. Only the combination of two separately insufficient
contributions is modeled. The numbers are abstract units of effect.
No physical formula for taste or souring is asserted. -/
def contributes (limit a b : Nat) : Prop :=
  a < limit ∧ b < limit ∧ limit ≤ a+b

def combinationBan (p : Option Person) (priest : Prop) (limit a b : Nat) : Prop :=
  p = none ∧ ¬ priest ∧ contributes limit a b

theorem decisive_range (t a b : Nat) (priest : Prop) :
    (combinationBan none priest t a b ∧
      ¬ combinationBan (some «shimon-bar-yochai») priest t a b) ↔
    ¬ priest ∧ max a b < t ∧ t ≤ a+b := by
  simp [combinationBan,contributes]
  omega

theorem minimum_other (t a : Nat) (small : a < t) (positive : 0 < a) :
    let gap := t-a
    combinationBan none False t a gap ∧
    ¬ combinationBan (some «shimon-bar-yochai») False t a gap ∧
    ∀ b, b < gap → ¬ contributes t a b := by
  simp [combinationBan, contributes]
  exact ⟨by omega,fun b => by omega⟩

/-! 2:8:4–5. Alternatives are accounts of the resemblance between
father and son. We track cited reasons, not every view they held. -/
inductive Reason where
  | badTaste | aftergrowth | combineNames
  deriving DecidableEq

inductive Account where
  | opening | abbaMari | caesarea

def invokes (account : Account) (reason : Reason) : Prop :=
  match account with
  | .opening => reason = .badTaste
  | .abbaMari => reason = .aftergrowth
  | .caesarea => reason = .badTaste ∨ reason = .combineNames

def follows (son father : Person) (a : Account) (r : Reason) : Prop :=
  son = «rabbi-elazar-b-shimon» ∧ father = «shimon-bar-yochai» ∧
    invokes a r ∧ r ≠ .combineNames

theorem no_unique_rationale :
    (∀ a, ∃ r, follows «rabbi-elazar-b-shimon» «shimon-bar-yochai» a r) ∧
    ¬ (∃ r, ∀ a, follows «rabbi-elazar-b-shimon» «shimon-bar-yochai» a r) := by
  constructor
  · intro a
    cases a
    · exact ⟨.badTaste,by simp [follows,invokes]⟩
    · exact ⟨.aftergrowth,by simp [follows,invokes]⟩
    · exact ⟨.badTaste,by simp [follows,invokes]⟩
  · rintro ⟨r,h⟩
    have a := h .opening
    have b := h .abbaMari
    cases r <;> simp [follows,invokes] at a b

def accountOf (p : Person) : Account :=
  if p = «rebbi-abba-mari» then .abbaMari else .opening

theorem alternative_reasons (r : Reason) :
    (follows «rabbi-elazar-b-shimon» «shimon-bar-yochai» (accountOf «rebbi-abba-mari») r ∨
     follows «rabbi-elazar-b-shimon» «shimon-bar-yochai» .caesarea r) ↔
    r ≠ .combineNames := by
  cases r <;> simp [follows,invokes,accountOf]

theorem mixed_precedent (r : Reason) :
    (invokes .caesarea r ∧
     ¬ follows «rabbi-elazar-b-shimon» «shimon-bar-yochai» .caesarea r) ↔
    r = .combineNames := by
  cases r <;> simp [follows,invokes]

end Talmud.Leaven
