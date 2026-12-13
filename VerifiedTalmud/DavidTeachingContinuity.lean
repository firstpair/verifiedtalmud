import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 2:5:5. The discussion explains Yoḥanan’s concern with attribution through David’s request that his words continue to be recited.
MODEL: Read lasting transmission as a later citation after every proposed bound. The model concerns one teaching, not physical longevity.
-/
namespace Talmud.DavidTeachingContinuity
open Catalog

def test (v : Person) (interpreter : Person) (quoted : Nat → Prop) := v=«king-david» ∧ interpreter=«rabbi-yochanan-b-napacha» ∧ ∀ n, ∃ t, n<t ∧ quoted t

theorem criterion (q : Nat → Prop) (h : test «king-david» «rabbi-yochanan-b-napacha» q) (cut : Nat) :
    test «king-david» «rabbi-yochanan-b-napacha» (fun t => cut<t ∧ q t) := by
  refine ⟨rfl,rfl,?_⟩
  intro n
  obtain ⟨t,k,l⟩ := h.2.2 (n+cut)
  exact ⟨t,by omega,by omega,l⟩

theorem boundary (q : Nat → Prop) (h : test «king-david» «rabbi-yochanan-b-napacha» q) :
    ¬∃ last, ∀ t, q t → t≤last := by
  rintro ⟨last,k⟩
  obtain ⟨t,g,p⟩ := h.2.2 last
  have := k t p
  omega

end Talmud.DavidTeachingContinuity
