import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RequestInversion
open Catalog

/- SOURCE: Yevamot 63a:12–13.
MODELING: Only the two dishes in the narrative. Encode Rav’s requests by a Boolean. The account of his son concerns mediation, not an endorsement of reversing messages. -/

def serves (request : Bool) := !request
def succeeds (sender via : Person) (relay : Bool → Bool) :=
  sender = «rav» ∧ via = «rav-hiyya-b-rav» ∧ ∀ x, serves (relay x) = x

def attribution13 : List String := ["כי", "גדל", "חייא", "בריה", "אפיך", "לה", "אמר", "ליה", "איעליא", "לך", "אמך", "אמר", "ליה", "אנא", "הוא", "דקא", "אפיכנא", "לה", "אמר", "ליה", "היינו", "דקא", "אמרי", "אינשי", "דנפיק", "מינך", "טעמא", "מלפך", "את", "לא", "תעביד", "הכי", "שנאמר", "(ירמיהו", "ט,", "ד)", "למדו", "לשונם", "דבר", "שקר", "העוה", "וגו'"]

def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((attribution13.drop 33).take 1 = ["(ירמיהו"]) else
  false

theorem onlyRelay (r : Bool → Bool) :
    (participant «jeremiah» = true) ∧
    (succeeds «rav» «rav-hiyya-b-rav» r ↔ r = serves) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    funext x
    have e := h.2.2 x
    change (!r x) = x at e
    exact (Bool.not_eq_eq_eq_not.mp e)
  · rintro rfl
    exact ⟨rfl,rfl,fun x => by simp [serves]⟩

theorem messageCost {r} (h : succeeds «rav» «rav-hiyya-b-rav» r) :
    (participant «jeremiah» = true) ∧
    (∀ x, r x ≠ x) := by
  refine ⟨by decide, ?_⟩
  rw [(onlyRelay _).2.mp h]
  intro x
  cases x <;> decide

theorem outcomeAlone :
    (participant «jeremiah» = true) ∧
    (∃ r : Bool → Bool, succeeds «rav» «rav-hiyya-b-rav» r ∧
      (∀ x, serves (r x) = id x) ∧ serves ≠ id) := by
  refine ⟨by decide, ?_⟩
  exact ⟨serves,(onlyRelay _).2.mpr rfl,fun x => by simp [serves],
    fun h => absurd (congrFun h true) (by decide)⟩

end Talmud.RequestInversion
