import VerifiedTalmud.Catalog
/-! 4:8:1–2. INFERENCE The timing constraint on support under the settlement differs from the commendation of voluntary support. -/
namespace Talmud.YavnehSupport
open Catalog

def after (dies : Nat) (benefit : Nat → Prop) := ∀ t, benefit t → dies < t
def parallel (p : Person) (sons daughters : Nat → Prop) :=
  p = «rabbi-elazar-b-azaryah» ∧ ∀ t, daughters t → sons t
def commend (p : Person) (give : Nat → Prop) (t : Nat) := p = «rabbi-yohanan-b-berokah» ∧ give t

theorem later (d : Nat) (s g : Nat → Prop)
    (hs : after d s) (h : parallel «rabbi-elazar-b-azaryah» s g) : after d g :=
  fun t ht => hs t (h.2 t ht)

theorem separate (d t : Nat) (time : t < d) (s g v : Nat → Prop)
    (hs : after d s) (h : parallel «rabbi-elazar-b-azaryah» s g) (hv : commend «rabbi-yohanan-b-berokah» v t) :
    v t ∧ ¬ g t := by
  refine ⟨hv.2, fun hg => ?_⟩
  have := later d s g hs h t hg
  omega

end Talmud.YavnehSupport
