import VerifiedTalmud.Catalog
import VerifiedTalmud.OnionLeaves

namespace Talmud.OnionGrowth
open Catalog
set_option autoImplicit false

/-! The Bavli's positive יכולין is not the Jerusalem אינן
יכולין. Compare evidentiary conditions, not complete rulings. -/
open OnionLeaves (Test)
def indicated (t : Test) (dark pulls : Prop) :=
  match t with
  | .color => dark
  | .pulling => pulls

theorem disagreement (t : Test) (d p : Prop) :
    ¬ (indicated t d p ↔ OnionLeaves.indicated t d p) ↔
      OnionLeaves.source t = some «rabbi-hanina-b-antigonos» := by
  cases t <;> simp [indicated,OnionLeaves.indicated,OnionLeaves.source]
  <;> grind

theorem exhaustive (p d : Prop) :
    indicated .pulling d p ∨ OnionLeaves.indicated .pulling d p :=
  Classical.em p

theorem exclusive (p d : Prop) :
    ¬(indicated .pulling d p ∧ OnionLeaves.indicated .pulling d p) := by
  exact fun h => h.2 h.1

theorem no_common_classifier (t : Test) :
    (∃ f : Prop → Prop → Prop, ∀ d p,
      (f d p ↔ indicated t d p) ∧ (f d p ↔ OnionLeaves.indicated t d p)) ↔
      OnionLeaves.source t ≠ some «rabbi-hanina-b-antigonos» := by
  constructor
  · rintro ⟨f,h⟩ e
    exact (disagreement t True True).mpr e
      ((h True True).1.symm.trans (h True True).2)
  · intro h
    exact ⟨indicated t,fun d p => ⟨Iff.rfl,Classical.byContradiction
      (fun k => h ((disagreement t d p).mp k))⟩⟩

/-- Model the rejected inference to a general neutralization rule. -/
def permits (neutralized crushed : Prop) := neutralized ∨ crushed

theorem inference_limit (c : Prop) :
    (∀ neutral, permits neutral c → neutral) ↔ ¬c := by
  constructor
  · exact fun h hc => h False (Or.inr hc)
  · exact fun h _ v => v.resolve_right h

theorem lost_evidence :
    ¬ ∃ f : Prop → Prop, ∀ n c : Prop, f (permits n c) ↔ n := by
  rintro ⟨f,h⟩
  have a := h True False
  have b := h False True
  simp [permits] at a b
  contradiction

end Talmud.OnionGrowth
