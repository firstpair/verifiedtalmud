import VerifiedTalmud.Catalog

namespace Talmud.PortDeadline
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 4:2:1–2.
MODELING: Distinguish entering the permitted domain from reaching port. Assume entry persists through docking and a port configuration where the prior observation matters. This models Gamliel’s stated reason, without a claim that it is the only possible basis. -/

def ground (p : Person) (enter dark dock : Nat) :=
  p = «rabban-gamliel» ∧ enter < dark ∧ enter ≤ dock

theorem delay (e d k : Nat) (h : e < d) :
    (ground «rabban-gamliel» e d (e+k) ∧ d ≤ e+k) ↔ d-e ≤ k := by
  simp [ground]
  <;> omega

theorem ambiguous (d dock : Nat) (positive : 0 < d) (late : d ≤ dock) :
    ∃ e f, e ≤ dock ∧ f ≤ dock ∧ ground «rabban-gamliel» e d dock ∧
      ¬ground «rabban-gamliel» f d dock := by
  exact ⟨d-1,d,by simp [ground]; omega⟩

theorem cut (d dock e : Nat) (_h : ground «rabban-gamliel» e d dock)
    (k : Nat) (late : d ≤ dock) :
    ¬ground «rabban-gamliel» (e+k) d dock ↔ d-e ≤ k := by
  simp [ground] at *
  <;> omega

end Talmud.PortDeadline
