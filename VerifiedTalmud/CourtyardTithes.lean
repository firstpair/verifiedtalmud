import VerifiedTalmud.Catalog

namespace Talmud.CourtyardTithes
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Maasrot 3:3:1,4–5.
MODEL: Keep each statement as a sufficient condition. Agreement on
the two courtyards is an additional constraint, not a converse
silently supplied to Rabbi Akiva's exemption. -/

def positive (p : Person) (guarded atEase : Prop) : Prop :=
  (p = «rabbi-yishmael-b-elisha» ∧ guarded) ∨ (p = «rabbi-nehemiyah» ∧ atEase)

def negative (p : Person) (shared unchallenged : Prop) : Prop :=
  (p = «rabbi-akiva» ∧ shared) ∨ (p = «rabbi-yose-b-chalafta» ∧ unchallenged)

theorem consistency (g e s u : Prop) :
    (∃ verdict : Prop, (∀ p, positive p g e → verdict) ∧
      (∀ p, negative p s u → ¬ verdict)) ↔
    ¬ ((positive «rabbi-yishmael-b-elisha» g e ∨ positive «rabbi-nehemiyah» g e) ∧
       (negative «rabbi-akiva» s u ∨ negative «rabbi-yose-b-chalafta» s u)) := by
  constructor
  · rintro ⟨v,yes,no⟩ ⟨hp,hn⟩
    exact hn.elim (no _) (no _) (hp.elim (yes _) (yes _))
  · intro h
    refine ⟨g ∨ e, ?_, ?_⟩
    · rintro _ (⟨_,a⟩|⟨_,a⟩)
      · exact .inl a
      · exact .inr a
    · intro p neg pos
      apply h
      constructor
      · exact pos.elim (fun a => .inl (.inl ⟨rfl,a⟩)) (fun a => .inr (.inr ⟨rfl,a⟩))
      · exact neg.elim (fun a => .inl (.inl ⟨rfl,a.2⟩)) (fun a => .inr (.inr ⟨rfl,a.2⟩))

/-- Both may object in the equal-status cases. In the mixed case
only the landlord may object to the other party. -/
inductive Occupants where
  | partners | tenants | mixed

def reciprocal (p : Person) (o : Occupants) : Prop :=
  p = «rabbi-yonah» ∧ o ≠ .mixed

def literal (reporter source : Person) (o : Occupants) : Prop :=
  reporter = «rabbi-shimon-b-elazar» ∧ source = «rabbi-akiva» ∧ o = .partners

theorem objection_insufficient :
    ¬ ∃ f : Prop → Prop, ∀ o, literal «rabbi-shimon-b-elazar» «rabbi-akiva» o ↔
        f (reciprocal «rabbi-yonah» o) := by
  rintro ⟨f,h⟩
  have a := h .partners
  have b := h .tenants
  simp [literal,reciprocal] at a b
  exact b a

inductive Court where
  | inner | outer

def binds (p : Person) (c : Court) : Prop :=
  p = «rabbi-yehudah-b-ilai» ∧ c = .inner

def addsNothing (asker responder : Person) (v : Court → Prop) : Prop :=
  asker = «rebbi-abun-b-rebbi-hiyya» ∧ responder = «rav-zera» ∧
    ∀ c, v c ↔ binds «rabbi-yehudah-b-ilai» c

theorem nested_agreement (v : Court → Prop)
    (outside : negative «rabbi-akiva» True False → ¬ v .outer) :
    addsNothing «rebbi-abun-b-rebbi-hiyya» «rav-zera» v ↔ v .inner := by
  have o := outside (.inl ⟨rfl,trivial⟩)
  constructor
  · intro h
    exact (h.2.2 .inner).mpr ⟨rfl,rfl⟩
  · intro h
    refine ⟨rfl,rfl,?_⟩
    intro c
    cases c <;> simp [binds,h,o]

/-! SOURCE: 3:4:1–4. Compare the two estimates, keeping the personal
estimate distinct from a rule applying to all. -/
def fits (p : Person) (r l m : Nat) : Prop :=
  let cap := if p = «shimon-bar-yochai» then 1
             else if p = «rabbi-elazar-b-shimon» then 3 else 0
  r ≤ cap ∧ l ≤ cap ∧ m ≤ cap

theorem estimate_gap (r l m : Nat) :
    (fits «rabbi-elazar-b-shimon» r l m ∧ ¬ fits «shimon-bar-yochai» r l m) ↔
    2 ≤ max r (max l m) ∧ max r (max l m) ≤ 3 := by
  simp [fits, «rabbi-elazar-b-shimon», «shimon-bar-yochai»]
  omega

theorem maximum_load (p : Person)
    (named : p = «shimon-bar-yochai» ∨ p = «rabbi-elazar-b-shimon») (n : Nat) :
    (∃ r l m, fits p r l m ∧ r+l+m = n) ↔
    n ≤ (if p = «shimon-bar-yochai» then 3 else 9) := by
  rcases named with rfl | rfl
  · simp [fits]
    constructor
    · rintro ⟨r,l,m,⟨_,_,_⟩,h⟩
      omega
    · intro h
      exact ⟨min n 1, min (n-1) 1, n-2, by omega⟩
  · simp [fits, «shimon-bar-yochai», «rabbi-elazar-b-shimon»]
    constructor
    · rintro ⟨r,l,m,⟨_,_,_⟩,h⟩
      omega
    · intro h
      exact ⟨min n 3, min (n-3) 3, n-6, by omega⟩

theorem count_alone :
    ¬ ∃ rule : Nat → Prop, ∀ r l m, fits «shimon-bar-yochai» r l m ↔ rule (r+l+m) := by
  rintro ⟨f,h⟩
  have a := h 1 1 0
  have b := h 2 0 0
  simp [fits] at a b
  exact b a

/-- Rabbi Elazar's reply to his father-in-law: the usual counts
are one for unmixed, two with cold water, three with hot. -/
inductive Mixture where
  | plain | cold | hot

def ordinary : Mixture → Nat
  | .plain => 1 | .cold => 2 | .hot => 3

def exchange (guest host : Person) (usual : Prop) (mix : Mixture) (n : Nat) : Prop :=
  guest = «rabbi-elazar-b-shimon» ∧ host = «rebbi-simeon-b-rebbi-yose-b-laqonia» ∧
    (usual → n = ordinary mix)

theorem inference_needs_context (usual : Prop) :
    (∀ m, exchange «rabbi-elazar-b-shimon» «rebbi-simeon-b-rebbi-yose-b-laqonia»
      usual m 1 → m = .plain) ↔ usual := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hu
    exact nomatch h .cold ⟨rfl,rfl,fun a => (hu a).elim⟩
  · intro h m hm
    have e := hm.2.2 h
    cases m <;> simp [ordinary] at *

/-! DISPUTE: 3:4:7. The two transmissions offer alternative grounds
for counting a cluster. No exclusive choice between them is imposed. -/
def reports (source subject : Person) (follows cut snack : Prop) : Prop :=
  source = «rabbi-yochanan-b-napacha» ∧ subject = «rabbi-tarfon» ∧
  (follows ∨ cut) ∧ (follows ∨ snack)

theorem common_reading (f c s : Prop) :
    reports «rabbi-yochanan-b-napacha» «rabbi-tarfon» f c s ↔
    f ∨ (c ∧ s) := by
  simp [reports, or_and_left]

def defer (p authority : Person) (sabbath inside : Prop) : Prop :=
  p = «rabbi-natan-habavli» ∧ authority = «rabbi-eliezer-b-hyrcanus» ∧
    ¬ sabbath ∧ ¬ inside

theorem permission_cannot_persist :
    ¬ ∃ f : Prop → Prop, ∀ inside : Prop,
      (defer «rabbi-natan-habavli» «rabbi-eliezer-b-hyrcanus» False inside ↔ f True) := by
  rintro ⟨f,h⟩
  have a := h False
  have b := h True
  simp [defer] at a b
  exact b a

end Talmud.CourtyardTithes
