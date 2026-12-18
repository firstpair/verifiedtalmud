import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 46b:15. Rabba's incident as expanded by the reports in 46b:14. The suggestion that experts are necessary is challenged.
MODEL: Use the cumulative three-person reading reflected in the next unit. Compare a minimum of three with an additional expertise requirement.
-/
namespace Talmud.ExpertPanel
open Catalog

def accepts (strict : Bool) (present experts : Nat) :=
  3 ≤ present ∧ (strict = true → 3 ≤ experts)

def incident (member : Person) (present experts : Nat) :=
  member = «rabbi-oshaya-b-rabi» ∧ present=3 ∧ experts=3

def panel : List Person := [«hiyya-bar-rabbi-yevamot», «rabbi-oshaya-b-rabi», «oshaya-bar-hiyya-yevamot»]
def accounts : List (Person × Person) := [(«rabbah-b-nachmani», «hiyya-bar-rabbi-yevamot»), («rav-yosef-b-chiyya», «rabbi-oshaya-b-rabi»), («rav-safra», «oshaya-bar-hiyya-yevamot»)]

theorem observation (n e : Nat) (h : incident «rabbi-oshaya-b-rabi» n e) : (panel = [«hiyya-bar-rabbi-yevamot», «rabbi-oshaya-b-rabi», «oshaya-bar-hiyya-yevamot»] ∧ panel.Nodup ∧ accounts.map Prod.snd = panel ∧ accounts.map Prod.fst = [«rabbah-b-nachmani», «rav-yosef-b-chiyya», «rav-safra»]) ∧
    (∀ b, accepts b n e) := by
  refine ⟨by decide, ?_⟩
  simp [incident] at h
  simp [accepts,h]

theorem separates (n e : Nat) :
    (accepts false n e ∧ ¬ accepts true n e) ↔ 3 ≤ n ∧ e < 3 := by
  simp [accepts]; omega

theorem cannotInfer :
    ¬ ∀ b, (∀ n e, incident «rabbi-oshaya-b-rabi» n e → accepts b n e) →
      ∀ n e, accepts b n e → 3 ≤ e := by
  intro h
  have q := h false (fun n e p => (observation n e p).2 false) 3 2 (by simp [accepts])
  omega

end Talmud.ExpertPanel
