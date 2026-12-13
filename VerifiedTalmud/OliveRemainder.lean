import VerifiedTalmud.Catalog
/-! Berakhot 39a:1–3. Model quantities in a common unit.
The standard is a medium olive. The olive served to Rabbi Yoḥanan
was larger. Discarding the pit may still leave the required amount. -/
namespace Talmud.OliveRemainder
open Catalog

def enough (p : Person) (whole pit medium : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ 0 < medium ∧ medium ≤ whole-pit
theorem threshold (w pit m : Nat) (pos : 0 < m) : enough «rabbi-yochanan-b-napacha» w pit m ↔ m+pit ≤ w := by
  simp [enough]
  omega
theorem strict (w pit m : Nat) (p : 0 < pit) (h : enough «rabbi-yochanan-b-napacha» w pit m) : m < w := by
  unfold enough at h
  omega
theorem largeAlone : ¬∀ w pit m, 0 < m → m < w → pit < w → enough «rabbi-yochanan-b-napacha» w pit m := by
  intro h
  have := h 5 2 4 (by decide) (by decide) (by decide)
  unfold enough at this
  omega
theorem smallerPit (w a b m : Nat) (h : enough «rabbi-yochanan-b-napacha» w a m) (k : b ≤ a) :
    enough «rabbi-yochanan-b-napacha» w b m := by
  unfold enough at *
  exact ⟨rfl,by omega⟩

end Talmud.OliveRemainder
