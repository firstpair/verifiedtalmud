import VerifiedTalmud.Catalog

namespace Talmud.FestivalLament
open Catalog

/- SOURCE: Jerusalem Moed Katan 3:9:1–2.
MODELING: Separate the timing of collective responses from the
question whether a particular practice had rabbinic approval.
Keep the ambiguous act described as "outside" abstract. -/

def chorus {I : Type} (response : I → Nat) := ∀ i j, response i = response j
def dirge {I : Type} (leader : Nat) (response : I → Nat) := ∀ i, leader < response i

theorem timingInsufficient {I : Type} (leader : Nat) :
    ∃ r : I → Nat, chorus r ∧ dirge leader r := by
  exact ⟨fun _ => leader+1,fun _ _ => rfl,fun _ => Nat.lt_succ_self _⟩

theorem distinguishLeader {I : Type} [Nonempty I] (t : I → Nat) (start : Nat) :
    ¬ ((∀ i, t i = start) ∧ dirge start t) := by
  rintro ⟨h,d⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  have := d i
  rw [h] at this
  exact Nat.lt_irrefl _ this

def inquiry (subject : Person) (occurred assumed confirmed : Prop) :=
  (subject = «rebbi-dositheos» ∨ subject = «rebbi-crispus») ∧
    occurred ∧ assumed ∧ ¬ confirmed

theorem inferenceFails (subject : Person) (p a c : Prop) (h : inquiry subject p a c) :
    ¬ ((p ∧ a) → c) := by
  exact fun k => h.2.2.2 (k ⟨h.2.1,h.2.2.1⟩)

theorem bothInquiries (subject : Person) :
    (∀ approve : Person → Prop,
      inquiry «rebbi-dositheos» True True (approve «rebbi-dositheos») →
      inquiry «rebbi-crispus» True True (approve «rebbi-crispus») →
      ¬ approve subject) ↔
    subject = «rebbi-dositheos» ∨ subject = «rebbi-crispus» := by
  constructor
  · intro rule
    apply Classical.byContradiction
    intro outside
    exact rule (fun x => subject = x)
      ⟨.inl rfl,trivial,trivial,fun h => outside (.inl h)⟩
      ⟨.inr rfl,trivial,trivial,fun h => outside (.inr h)⟩ rfl
  · rintro (rfl|rfl) _ hd hc
    · exact hd.2.2.2
    · exact hc.2.2.2

end Talmud.FestivalLament
