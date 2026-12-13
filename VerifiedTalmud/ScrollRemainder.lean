import VerifiedTalmud.Catalog

namespace Talmud.ScrollRemainder
open Catalog
set_option autoImplicit false

/- True for an entry associated with Hanukkah or Purim.
   Compare the concluding scope division only after the Temple period. -/
def active (p : Person) (temple : Prop) :=
  p = «rabbi-meir» ∨ (p = «rabbi-yose-b-chalafta» ∧ temple)

theorem disputed (t : Prop) :
    active «rabbi-meir» t ∧ ¬active «rabbi-yose-b-chalafta» t ↔ ¬t := by
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [active,Ne.symm h]

theorem neither_uniform (R : Bool → Prop) (festivals : R true) (others : ¬R false) :
    ¬∃ p, ∀ day, R day ↔ active p False := by
  rintro ⟨p,f⟩
  exact others ((f false).mpr ((f true).mp festivals))

theorem unique_selection (pick : Bool → Person)
    (choices : ∀ d, pick d = «rabbi-meir» ∨ pick d = «rabbi-yose-b-chalafta»)
    (matchesRule : ∀ d, active (pick d) False ↔ d = true) :
    pick true = «rabbi-meir» ∧ pick false = «rabbi-yose-b-chalafta» := by
  have t := (matchesRule true).mpr rfl
  have f := matchesRule false
  have opts := choices false
  simp [active] at t f
  exact ⟨t,opts.resolve_left f⟩

end Talmud.ScrollRemainder
