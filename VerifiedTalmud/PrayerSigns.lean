import VerifiedTalmud.Catalog

/-! Berakhot 31a:27–31b:5 and Jerusalem Berakhot 4:1:3–4.
No particular Rav Hamnuna is selected. MODELING: test only these four
requirements. The appearance of intoxication is independent of its truth. -/
namespace Talmud.PrayerSigns
open Catalog

structure State where
  attentive : Prop
  movesLips : Prop
  raisedVoice : Prop
  drunk : Prop

def bavli (subject : Person) (s : State) :=
  subject = «hannah» ∧ s.attentive ∧ s.movesLips ∧ ¬ s.raisedVoice ∧ ¬ s.drunk

def jerusalem (teacher : Person) (s : State) :=
  teacher = «rabbi-yose-b-chanina» ∧ s.attentive ∧ s.movesLips ∧ ¬ (s.raisedVoice ∨ s.drunk)

theorem concordance (s : State) :
    bavli «hannah» s ↔ jerusalem «rabbi-yose-b-chanina» s := by
  simp only [bavli,jerusalem]
  grind

theorem quiet (s : State) (a : s.attentive) (d : ¬ s.drunk) :
    jerusalem «rabbi-yose-b-chanina» s ↔ s.movesLips ∧ ¬ s.raisedVoice := by
  simp [jerusalem,a,d]

theorem thought_alone (s : State) :
    ¬ bavli «hannah» {s with movesLips := False, raisedVoice := False} := by
  simp [bavli]

theorem unseen (s : State) :
    (∃ a d, bavli «hannah» {s with attentive := a, drunk := d}) ↔
      s.movesLips ∧ ¬ s.raisedVoice := by
  constructor
  · rintro ⟨a,d,h⟩
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  · rintro ⟨l,v⟩
    exact ⟨True,False,rfl,trivial,l,v,id⟩

theorem no_visible_test :
    ¬ ∃ f : Prop → Prop → Prop, ∀ s : State, f s.movesLips s.raisedVoice ↔ bavli «hannah» s := by
  rintro ⟨f,h⟩
  have ok := (h ⟨True,True,False,False⟩).mpr ⟨rfl,trivial,trivial,id,id⟩
  exact ((h ⟨True,True,False,True⟩).mp ok).2.2.2.2 trivial

inductive Response where | explain | appease | bless
  deriving DecidableEq
open Response

def owes (suspect accused : Person) (mistaken : Prop) (p : Person) (act : Response) :=
  mistaken ∧ p = (if act = explain then accused else suspect)

theorem division_of_roles (p : Person) (a : Response) :
    owes «eli» «hannah» True p a ↔
      (p = «hannah» ∧ a = explain) ∨ (p = «eli» ∧ (a = appease ∨ a = bless)) := by
  cases a <;> simp [owes]

theorem joint (m : Prop) (p : Person) :
    (owes «eli» «hannah» m p appease ∧ owes «eli» «hannah» m p bless) ↔
    m ∧ p = «eli» := by simp [owes]

theorem cannot_exchange (m : Prop) (p : Person) :
    ¬ (owes «eli» «hannah» m p explain ∧ owes «eli» «hannah» m p bless) := by
  have ne : «hannah» ≠ «eli» := by decide
  simp [owes]
  grind

theorem correction (s : State) (valid : bavli «hannah» s) (suspects : Prop) :
    owes «eli» «hannah» (suspects ∧ ¬ s.drunk) «eli» bless ↔ suspects := by
  simp [owes,valid.2.2.2.2]

end Talmud.PrayerSigns
