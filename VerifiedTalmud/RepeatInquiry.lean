import VerifiedTalmud.Catalog

namespace Talmud.RepeatInquiry
open Catalog
set_option autoImplicit false

/- true denotes a different husband. Compare the testimony as an existence
    claim with the examples and with Rabbi Akiva's interpretation. -/
def testimony (witness : Person) (R : Bool → Prop) :=
  witness = «nehemiah-the-ditch-digger» ∧ ∃ b, R b

def reading (authority : Person) (R : Bool → Prop) :=
  authority = «rabbi-akiva» ∧ ∀ b, R b ↔ b = true

theorem compatible (R : Bool → Prop) (h : reading «rabbi-akiva» R) :
    testimony «nehemiah-the-ditch-digger» R ∧ ¬R false :=
  ⟨⟨rfl,true,(h.2 true).mpr rfl⟩,fun f => Bool.noConfusion ((h.2 false).mp f)⟩

theorem countercase (R : Bool → Prop) (h : R false) :
    testimony «nehemiah-the-ditch-digger» R ∧ ¬reading «rabbi-akiva» R := by
  exact ⟨⟨rfl,false,h⟩,fun a => (compatible R a).2 h⟩

theorem extension (R : Bool → Prop)
    (changed : R true) (same : R false) (A : Bool → Prop) (h : reading «rabbi-akiva» A) :
    (∀ b, A b → R b) ∧ (∀ b, R b ∧ ¬A b ↔ b = false) := by
  constructor
  · intro b _
    cases b <;> assumption
  · intro b
    cases b <;> simp [h.2,changed,same]

end Talmud.RepeatInquiry
