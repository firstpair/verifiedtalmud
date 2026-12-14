import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 1:5:8. Among persons required to recite, distinguish omission
of the declaration from failure to deposit. The quantification over many
offerings below is a model for comparing rules, not a joint ceremony.
-/

namespace Talmud.FirstFruitActs
open Catalog

def valid (sage : Person) (deposited declared : Prop) :=
  deposited ∧ (sage = «rabbi-yochanan-b-napacha» ∨ sage = «rabbi-akiva» ∧ declared)

theorem distinguishes (d r : Prop) :
    (valid «rabbi-yochanan-b-napacha» d r ∧ ¬valid «rabbi-akiva» d r) ↔
    d ∧ ¬r := by
  simp [valid, «rabbi-yochanan-b-napacha», «rabbi-akiva»]
  grind

theorem familyAgreement {α : Type} (deposit recite : α → Prop) :
    (∀ x, valid «rabbi-yochanan-b-napacha» (deposit x) (recite x) ↔
      valid «rabbi-akiva» (deposit x) (recite x)) ↔
      ∀ x, deposit x → recite x := by
  simp [valid, «rabbi-yochanan-b-napacha», «rabbi-akiva»]

theorem unsupportedConverse :
    ∃ d r, ¬ valid «rabbi-akiva» d r ∧ ¬ valid «rabbi-yochanan-b-napacha» d r ∧ r := by
  exact ⟨False, True, fun h => h.1, fun h => h.1, trivial⟩

def ground (reporter : Person) (universal repeated : Prop) :=
  (reporter = «rabbi-yaakov-b-acha» ∧ universal) ∨
  (reporter = «rabbi-tanhuma-b-abba» ∧ repeated)

theorem groundsSeparate (u r : Prop) :
    (ground «rabbi-yaakov-b-acha» u r ↔ ground «rabbi-tanhuma-b-abba» u r) ↔
      (u ↔ r) := by
  simp [ground, «rabbi-yaakov-b-acha», «rabbi-tanhuma-b-abba»]

end Talmud.FirstFruitActs
