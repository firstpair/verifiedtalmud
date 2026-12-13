import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:1:4. The opening inference concerns the majority measurement,
not Judah's exemption. Model Hilqiah's precaution by a bounded upward error.
Each cubit has k positive subdivisions. No error bound is given in the text.
-/

namespace Talmud.BeamEndpoint
open Catalog

def endpoint (sage : Person) (k upper : Nat) :=
  upper < 20*k ∨ sage = «rav» ∧ upper = 20*k

def guarded (report : Person) (k upper uncertainty : Nat) :=
  report = «rebbi-hilqiah» ∧ ∀ actual, upper ≤ actual → actual ≤ upper + uncertainty →
    endpoint «rav» k actual

theorem boundary (k u : Nat) :
    (endpoint «rav» k u ∧ ¬endpoint «rabbi-yochanan-b-napacha» k u) ↔
      u = 20*k := by
  simp [endpoint, «rav», «rabbi-yochanan-b-napacha»]
  omega

theorem entireBeam (k base thickness : Nat) :
    (endpoint «rabbi-yochanan-b-napacha» k base ∧
      ¬endpoint «rabbi-yochanan-b-napacha» k (base + thickness)) ↔
      base < 20*k ∧ 20*k-base ≤ thickness := by
  simp [endpoint, «rav», «rabbi-yochanan-b-napacha»]
  omega

theorem worstCase (k u e : Nat) :
    guarded «rebbi-hilqiah» k u e ↔ u + e ≤ 20*k := by
  constructor
  · intro h
    have bound := h.2 (u+e) (by omega) (by omega)
    unfold endpoint at bound
    omega
  · intro h
    refine ⟨rfl, fun actual _ upper => ?_⟩
    simp [endpoint]
    omega

theorem practicalAgreement (k u : Nat) :
    guarded «rebbi-hilqiah» k u 1 ↔ endpoint «rabbi-yochanan-b-napacha» k u := by
  rw [worstCase]
  simp [endpoint, «rav», «rabbi-yochanan-b-napacha»]
  omega

theorem onlyOneStep (k e : Nat) (scale : 0 < k) :
    (∀ u, guarded «rebbi-hilqiah» k u e ↔ endpoint «rabbi-yochanan-b-napacha» k u) ↔
    e = 1 := by
  constructor
  · intro h
    have strict := h (20*k)
    have inner := h (20*k-1)
    simp [worstCase, endpoint, «rav», «rabbi-yochanan-b-napacha»] at strict inner
    omega
  · rintro rfl
    exact practicalAgreement k

end Talmud.BeamEndpoint
