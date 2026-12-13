import VerifiedTalmud.Catalog
/-! 73b:8–10. DISPUTE A turn of the head without leaving distinguishes the standards. Leaving breaks continuity under either standard. -/
namespace Talmud.MidwifeContinuity
open Catalog

def trusted (p : Person) (left turned : Bool) :=
  left = false ∧ (p = «rabbi-eliezer-b-hyrcanus» → turned = false)

theorem difference (p : Person) (h : p ≠ «rabbi-eliezer-b-hyrcanus») (l t : Bool) :
    (trusted p l t ∧ ¬trusted «rabbi-eliezer-b-hyrcanus» l t) ↔ l = false ∧ t = true := by
  cases l <;> cases t <;> simp [trusted,h]

theorem stricter (p : Person) (l t : Bool) (h : trusted «rabbi-eliezer-b-hyrcanus» l t) : trusted p l t :=
  ⟨h.1, fun _ => h.2 rfl⟩

end Talmud.MidwifeContinuity
