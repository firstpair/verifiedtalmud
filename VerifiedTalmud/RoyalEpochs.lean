import VerifiedTalmud.Catalog
/-! 106b:20. CHRONOLOGY Keep the named affiliations distinct from the claim about lives not overlapping. The latter requires a separation assumption. -/
namespace Talmud.RoyalEpochs
open Catalog

def epoch (reporter subject king : Person) :=
  reporter = «rabbi-yochanan-b-napacha» ∧ ((subject = «doeg» ∧ king = «king-saul») ∨ (subject = «achitofel» ∧ king = «king-david»))

theorem different (a b : Person) (h : epoch «rabbi-yochanan-b-napacha» «doeg» a) (k : epoch «rabbi-yochanan-b-napacha» «achitofel» b) :
    a = «king-saul» ∧ b = «king-david» ∧ a ≠ b := by
  have d : «doeg» ≠ «achitofel» := by decide
  simp [epoch,d,Ne.symm d] at h k
  subst a; subst b; decide

theorem noMeeting (alive : Person → Nat → Prop) (period : Person → Nat → Prop)
    (h : ∀ p k, epoch «rabbi-yochanan-b-napacha» p k → ∀ t, alive p t → period k t)
    (sep : ∀ t, period «king-saul» t → ¬period «king-david» t) :
    ¬∃ t, alive «doeg» t ∧ alive «achitofel» t := by
  rintro ⟨t,a,b⟩
  exact sep t (h _ «king-saul» (by unfold epoch; decide) t a) (h _ «king-david» (by unfold epoch; decide) t b)

end Talmud.RoyalEpochs
