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

theorem observation (n e : Nat) (h : incident «rabbi-oshaya-b-rabi» n e) :
    ∀ b, accepts b n e := by
  simp [incident] at h
  simp [accepts,h]

theorem separates (n e : Nat) :
    (accepts false n e ∧ ¬ accepts true n e) ↔ 3 ≤ n ∧ e < 3 := by
  simp [accepts]; omega

theorem cannotInfer :
    ¬ ∀ b, (∀ n e, incident «rabbi-oshaya-b-rabi» n e → accepts b n e) →
      ∀ n e, accepts b n e → 3 ≤ e := by
  intro h
  have q := h false (fun n e p => observation n e p false) 3 2 (by simp [accepts])
  omega

end Talmud.ExpertPanel
