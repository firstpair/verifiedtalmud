import VerifiedTalmud.Catalog

namespace Talmud.RequestInversion
open Catalog

/- SOURCE: Yevamot 63a:12–13.
MODELING: Only the two dishes in the narrative. Encode Rav’s requests by a Boolean. The account of his son concerns mediation, not an endorsement of reversing messages. -/

def serves (request : Bool) := !request
def succeeds (sender via : Person) (relay : Bool → Bool) :=
  sender = «rav» ∧ via = «rav-hiyya-b-rav» ∧ ∀ x, serves (relay x) = x

theorem onlyRelay (r : Bool → Bool) :
    succeeds «rav» «rav-hiyya-b-rav» r ↔ r = serves := by
  constructor
  · intro h
    funext x
    have e := h.2.2 x
    change (!r x) = x at e
    exact (Bool.not_eq_eq_eq_not.mp e)
  · rintro rfl
    exact ⟨rfl,rfl,fun x => by simp [serves]⟩

theorem messageCost {r} (h : succeeds «rav» «rav-hiyya-b-rav» r) :
    ∀ x, r x ≠ x := by
  rw [(onlyRelay _).mp h]
  intro x
  cases x <;> decide

theorem outcomeAlone :
    ∃ r : Bool → Bool, succeeds «rav» «rav-hiyya-b-rav» r ∧
      (∀ x, serves (r x) = id x) ∧ serves ≠ id := by
  exact ⟨serves,(onlyRelay _).mpr rfl,fun x => by simp [serves],
    fun h => absurd (congrFun h true) (by decide)⟩

end Talmud.RequestInversion
