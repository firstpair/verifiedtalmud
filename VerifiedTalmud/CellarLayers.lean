import VerifiedTalmud.Catalog

namespace Talmud.CellarLayers
open Catalog

/- SOURCE: Jerusalem Pesachim 1:1:1,17.
MODELING: The cellar discussion distinguishes one surrounding layer
from two for a stack in the middle of the room. Model accessible
layers by depth from zero. Test the alternative explanation for leaven
in an unused section independently of the geometric comparison. -/

def peel (teacher : Person) (depth height : Nat) :=
  depth < height ∧ ((teacher = «rav-huna» ∧ depth < 1) ∨
    (teacher = «bar-kappara» ∧ depth < 2))

theorem extraLayer (d h : Nat) :
    (peel «bar-kappara» d h ∧ ¬ peel «rav-huna» d h) ↔ d = 1 ∧ 2 ≤ h := by
  simp [peel,«bar-kappara»,«rav-huna»]
  omega

theorem sameSearch (h : Nat) :
    (∀ d, peel «bar-kappara» d h ↔ peel «rav-huna» d h) ↔ h ≤ 1 := by
  simp [peel,«bar-kappara»,«rav-huna»]
  constructor
  · intro k
    have := k 1
    omega
  · intros
    omega

theorem interiorDepth (h : Nat) :
    (∃ d, d < h ∧ ¬ peel «bar-kappara» d h) ↔ 3 ≤ h := by
  constructor
  · rintro ⟨d,h,k⟩
    have e : ¬ d < 2 := fun a => k ⟨h,.inr ⟨rfl,a⟩⟩
    omega
  · exact fun k => ⟨2,by omega,by simp [peel]⟩

def explain (sage : Person) (found fallen placed : Prop) :=
  sage = «rebbi-phineas-from-yafo» ∧ (found → fallen ∨ placed)

theorem alternative (found placed : Prop) :
    (∀ falls, explain «rebbi-phineas-from-yafo» found falls placed → falls) ↔
      found ∧ ¬ placed := by
  constructor
  · intro k
    have := k False
    unfold explain at this
    grind
  · rintro ⟨f,p⟩ _ h
    exact (h.2 f).resolve_right p

theorem usedArea {I : Type} (f p : I → Prop) :
    (∃ falls : I → Prop, (∀ i, explain «rebbi-phineas-from-yafo» (f i) (falls i) (p i)) ∧
      ∀ i, ¬ falls i) ↔ ∀ i, f i → p i := by
  constructor
  · rintro ⟨_,h,k⟩ i a
    exact ((h i).2 a).resolve_left (k i)
  · exact fun h => ⟨fun _ => False,fun i => ⟨rfl,fun a => .inr (h i a)⟩,fun _ => id⟩

end Talmud.CellarLayers
