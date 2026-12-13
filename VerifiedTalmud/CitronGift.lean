import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai  3:3:6–7. The citron sent from Caesarea. The donor's convention
and the recipient's inference are distinct.
MODEL: two tithing routes only. Sending a complete fruit precludes
taking its own tithe. An alternative fruit would actually be used.
-/
namespace Talmud.CitronGift
open Catalog

def courtesy (teacher : Person) (selfTaken : Prop) :=
  teacher = «bar-kappara» ∧ ¬selfTaken

def practice (donor : Person) (spare selfTaken tithed : Prop) :=
  donor = «the-great-rebbi-yose» ∧ (tithed ↔ selfTaken ∨ spare)

theorem inferSpare (s t p : Prop)
    (c : courtesy «bar-kappara» t)
    (d : practice «the-great-rebbi-yose» s t p) :
    ¬s ↔ ¬p := by
  rw [d.2]
  simp [c.2]

theorem assumptionNeeded :
    ¬∃ decideSpare : Prop → Prop, ∀ spare selfTaken used tithed : Prop,
      courtesy «bar-kappara» selfTaken → (used → spare) →
      (tithed ↔ selfTaken ∨ used) → (decideSpare tithed ↔ spare) := by
  rintro ⟨f,h⟩
  have one := h True False False False ⟨rfl,id⟩ False.elim (by simp)
  have none := h False False False False ⟨rfl,id⟩ id (by simp)
  exact none.mp (one.mpr trivial)

def earlier (recipient ruler : Person) (sent exempt : Nat) :=
  recipient = «rabban-shimon-b-gamliel-(ii)» ∧ ruler = «rabi» ∧ sent < exempt

theorem laterExemption (sent exempt observed reach : Nat)
    (h : earlier «rabban-shimon-b-gamliel-(ii)» «rabi» sent exempt)
    (now : exempt ≤ observed) :
    (exempt - reach ≤ observed ∧ ¬exempt - reach ≤ sent) ↔ reach < exempt - sent := by
  unfold earlier at h
  omega

end Talmud.CitronGift
