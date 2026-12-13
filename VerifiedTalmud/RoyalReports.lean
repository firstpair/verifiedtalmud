import VerifiedTalmud.Catalog
/-! Niddah 30b:6,11. Reports attributed to Cleopatra are rival
pieces of testimony. Model reported days only. No biological claims follow. -/
namespace Talmud.RoyalReports
open Catalog

def report (p : Person) (male female : Nat) :=
  p = «cleopatra» ∧ male = 41 ∧ (female = 41 ∨ female = 81)
theorem gaps (m f : Nat) (h : report «cleopatra» m f) : f - m = 0 ∨ f - m = 40 := by
  unfold report at h
  omega
theorem divergence (m a b : Nat) (ha : report «cleopatra» m a) (hb : report «cleopatra» m b) (h : a < b) :
    a = m ∧ b = m + 40 := by
  unfold report at *
  omega
theorem independent : ¬∀ m f g, report «cleopatra» m f → report «cleopatra» m g → f = g := by
  intro h
  have := h 41 41 81 (by simp [report]) (by simp [report])
  omega
theorem common (m n a b : Nat) (ha : report «cleopatra» m a) (hb : report «cleopatra» n b) : m = n :=
  ha.2.1.trans hb.2.1.symm

end Talmud.RoyalReports
