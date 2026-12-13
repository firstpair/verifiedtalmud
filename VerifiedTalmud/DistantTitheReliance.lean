import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 32b:1-2. Rabbi presumes the first associate would avoid another’s serious transgression even by a lesser one. Rabban Shimon ben Gamliel rejects such reliance.
MODEL: Allow direct proof independently and test the disputed presumption only in the described distant-separation case.
-/
namespace Talmud.DistantTitheReliance
open Catalog

def test (v : Person) (e r : Prop) := v=«rabi» ∧ (e ∨ r) ∨ v=«rabban-shimon-b-gamliel-(ii)» ∧ e

theorem criterion (e r : Prop) :
    test «rabi» e r ∧ ¬test «rabban-shimon-b-gamliel-(ii)» e r ↔ ¬e ∧ r := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (e r : Prop) :
    test «rabi» True r ∧ test «rabban-shimon-b-gamliel-(ii)» True r ∧ ¬(test «rabi» e r ∧ test «rabban-shimon-b-gamliel-(ii)» e r) ↔ ¬e := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.DistantTitheReliance
