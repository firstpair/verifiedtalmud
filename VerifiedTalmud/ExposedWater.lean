import VerifiedTalmud.Catalog

namespace Talmud.ExposedWater
open Catalog

/- SOURCE: Jerusalem Sukkah 4:7:1–3.
MODELING: Distinguish replenishing a vessel after spillage from
disqualification for exposure. The teaching before Rabbi Yonah
blocks an attempted retrospective exception. Model Sabbatai’s
wine citation as a separate ground, not an automatic transfer
from a case about water. -/

inductive Liquid where | water | wine deriving DecidableEq

def refill (spilled exposed : Prop) := spilled ∨ exposed
def excluded (via audience : Person) (liquid : Liquid) (exposed : Prop) :=
  via = «rebbi-joshua-the-southerner» ∧ audience = «rabbi-yonah» ∧
    (liquid = .water ∨ liquid = .wine) ∧ exposed

theorem refillAlone (spilled exposed : Prop) :
    (refill spilled exposed ∧
      ¬ excluded «rebbi-joshua-the-southerner» «rabbi-yonah» .water exposed) ↔
      spilled ∧ ¬ exposed := by
  simp [refill,excluded]
  grind

theorem noReverseInference :
    ¬ ∃ test : Prop → Prop, ∀ s e, test (refill s e) ↔
      excluded «rebbi-joshua-the-southerner» «rabbi-yonah» .water e := by
  rintro ⟨_,h⟩
  have a := h True False
  have b := h False True
  simp [excluded,refill] at a b
  exact a b

theorem commonTest (x y : Liquid) (e f : Prop) :
    (excluded «rebbi-joshua-the-southerner» «rabbi-yonah» x e ↔
     excluded «rebbi-joshua-the-southerner» «rabbi-yonah» y f) ↔ (e ↔ f) := by
  cases x <;> cases y <;> simp [excluded]

def supports (teacher : Person) (water wine : Prop) (x : Liquid) :=
  match x with
  | .water => water
  | .wine => teacher = «rebbi-sabbatai» ∧ wine

theorem separateGrounds (w v : Prop) :
    (∀ x, supports «rebbi-sabbatai» w v x) ↔ w ∧ v := by
  constructor
  · exact fun h => ⟨h .water,(h .wine).2⟩
  · intro h x
    cases x
    · exact h.1
    · exact ⟨rfl,h.2⟩

theorem laterUse (x : Liquid) (exposed : Prop) :
    (∃ accepted : Prop, accepted ∧
      (excluded «rebbi-joshua-the-southerner» «rabbi-yonah» x exposed → ¬ accepted)) ↔
      ¬ exposed := by
  constructor
  · rintro ⟨_,k,h⟩ e
    exact h ⟨rfl,rfl,by cases x <;> simp,e⟩ k
  · exact fun n => ⟨True,trivial,fun h => (n h.2.2.2).elim⟩

end Talmud.ExposedWater
