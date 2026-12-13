import VerifiedTalmud.Catalog

/-! Jerusalem Gittin 9:10:1–2 and Beitzah 2:6:1, 2:7:1–2.
Two separate studies in the limits of publicly observable evidence.
No conclusions about personal status or practice are issued here. -/
namespace Talmud.PublicEvidence
open Catalog

/-- Fix the provenance check as passed. Model only the difference
over lamps in the betrothal case, with Zeira's objection as a rival
test. A publicly reported qualification blocks both tests. -/
def supports (speaker : Person) (talk lamps qualification : Prop) :=
  talk ∧ ¬qualification ∧
    (speaker = «rav-zera» ∨ speaker = «rabbi-yochanan-b-napacha» ∧ lamps)

theorem precise_gap (talk lamps q : Prop) :
    (supports «rav-zera» talk lamps q ∧
      ¬supports «rabbi-yochanan-b-napacha» talk lamps q) ↔ talk ∧ ¬q ∧ ¬lamps := by
  have d : «rabbi-yochanan-b-napacha» ≠ «rav-zera» := by decide
  simp [supports,d]
  grind

theorem both_reports (talk lamps q : Prop) :
    (supports «rav-zera» talk lamps q ∧
      supports «rabbi-yochanan-b-napacha» talk lamps q) ↔
    talk ∧ lamps ∧ ¬q := by
  have d : «rabbi-yochanan-b-napacha» ≠ «rav-zera» := by decide
  simp [supports,d]
  grind

theorem lamp_free_rule (talk q : Prop) :
    (∃ lamps : Prop, supports «rabbi-yochanan-b-napacha» talk lamps q) ↔
      ∀ lamps : Prop, supports «rav-zera» talk lamps q := by
  constructor
  · rintro ⟨_,h,k,_⟩ _
    exact ⟨h,k,.inl rfl⟩
  · intro h
    exact ⟨True,(h False).1,(h False).2.1,.inr ⟨rfl,True.intro⟩⟩

theorem no_invariant_test : ¬∃ criterion : Prop → Prop → Prop,
    ∀ talk lamps q, criterion talk q ↔
      supports «rabbi-yochanan-b-napacha» talk lamps q := by
  rintro ⟨_,h⟩
  have pass := (h True False False).mp ((h True True False).mpr
    ⟨True.intro,id,.inr ⟨rfl,True.intro⟩⟩)
  exact (pass.2.2.resolve_left (by decide)).2

/-- Separate the household's own baking practice from the scope
of the reported restriction. A private norm can be stricter. -/
def observed (family : Person) (large : Person → Prop) :=
  family = «rabban-gamliel» ∧ ¬large family

def witness (large allowed : Person → Prop) :=
  ∀ p, large p → allowed p

theorem household (large : Person → Prop) (h : observed «rabban-gamliel» large) :
    (∃ allowed, witness large allowed ∧ ∀ p, allowed p) ∧
    (∃ allowed, witness large allowed ∧ ¬allowed «rabban-gamliel») := by
  exact ⟨⟨fun _ => True,fun _ _ => True.intro, fun _ => True.intro⟩,⟨large,fun _ e => e,h.2⟩⟩

theorem public_ban (large : Person → Prop) (h : observed «rabban-gamliel» large) :
    (∃ allowed, witness large allowed ∧ ∀ p, ¬allowed p) ↔
      ∀ p, p ≠ «rabban-gamliel» → ¬large p := by
  constructor
  · rintro ⟨_,k,ban⟩ p _ e
    exact ban p (k p e)
  · intro outside
    refine ⟨large,fun _ e => e,fun p => ?_⟩
    by_cases eq : p = «rabban-gamliel»
    · exact eq.symm ▸ h.2
    · exact outside p eq

structure Visit where
  sweep : Prop
  sheets : Prop
  burn : Prop
  chests : Prop

def outcome (v : Visit) := (v.sweep ∨ v.sheets) ∧ (v.burn ∨ v.chests)

def report (host : Person) (v : Visit) :=
  host = «rabban-gamliel» ∧ ¬v.sweep ∧ ¬v.burn ∧ v.sheets ∧ v.chests

theorem alternatives (v : Visit) (a : ¬v.sweep) (b : ¬v.burn) :
    outcome v ↔ report «rabban-gamliel» v := by
  simp [report,outcome,a,b]

theorem same_effect :
    ∃ v w, report «rabban-gamliel» v ∧ outcome v ∧ outcome w ∧
      (v.sweep ≠ w.sweep ∧ v.burn ≠ w.burn) := by
  refine ⟨⟨False,True,False,True⟩,⟨True,False,True,False⟩,?_⟩
  simp [report,outcome]

end Talmud.PublicEvidence
