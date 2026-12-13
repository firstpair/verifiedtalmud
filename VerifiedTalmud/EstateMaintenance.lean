import VerifiedTalmud.Catalog

namespace Talmud.EstateMaintenance
open Catalog
set_option autoImplicit false

/-! Widow precedents and the distinct lifetime gift. The Usha
enactment is reported before its legal force is questioned. -/
inductive Event where | succession | married | died | gift
def report : Event → Person
  | .succession | .married => «ravin»
  | .died => «rabbi-yehuda-b-the-sister-of-rabbi-yosei-b-hanina»
  | .gift => «rabbi-shimon-b-lakish»

def widow (e : Event) := e ≠ .gift
def passedToHusband (e : Event) := e = .died

theorem novelty (e : Event) :
    widow e ∧ passedToHusband e ↔
    report e = «rabbi-yehuda-b-the-sister-of-rabbi-yosei-b-hanina» := by
  cases e <;> simp [report,widow,passedToHusband] <;> decide

theorem letters (e : Event) :
    widow e ∧ ¬passedToHusband e ↔ report e = «ravin» := by
  cases e <;> simp [report,widow,passedToHusband] <;> decide

def precedents (supported : Event → Prop) :=
  ∀ e, widow e → supported e

theorem distinction (g : Prop) :
    ∃ s, precedents s ∧ (s .gift ↔ g) := by
  refine ⟨fun e => widow e ∨ g,fun _ h => Or.inl h,?_⟩
  simp [widow]

theorem extra_rule (s : Event → Prop) (h : precedents s) :
    (∀ e, s e) ↔ ∀ e, report e = «rabbi-shimon-b-lakish» → s e := by
  constructor
  · exact fun k e _ => k e
  · intro k e
    by_cases w : widow e
    · exact h _ w
    · have i : e = .gift := Classical.byContradiction w
      exact k e (by subst e; rfl)

/-- Distinguish the observed intervention from the premise
that it would have been unnecessary under an enforceable rule. -/
def intervention (judge : Person) (enforceable needed : Prop) :=
  judge = «rabbi-yonatan» ∧ needed ∧ (enforceable → ¬needed)

theorem conclusion (law : Prop) :
    (∃ needed, intervention «rabbi-yonatan» law needed) ↔ ¬law := by
  constructor
  · rintro ⟨_,_,n,k⟩ h
    exact k h n
  · exact fun h => ⟨True,rfl,trivial,fun a _ => h a⟩

theorem weaker_observation (law : Prop) :
    ∃ needed happened : Prop, happened ∧ (needed → happened) ∧ (law → ¬needed) :=
  ⟨False,True,trivial,fun _ => trivial,fun _ => id⟩

end Talmud.EstateMaintenance
