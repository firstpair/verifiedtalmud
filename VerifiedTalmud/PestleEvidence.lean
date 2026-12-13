import VerifiedTalmud.Catalog
/-! Beitzah 14a:9–10. MODEL: only the two exclusions in
the argument are encoded. A clear sound rules out tilting, and
spices would produce a barking sound. No converse acoustic laws. -/
namespace Talmud.PestleEvidence
open Catalog

def clues (listener : Person) (clear barking tilt spices : Bool) :=
  listener = «rav-sheshet» ∧ (clear=true → tilt=false) ∧ (spices=true → barking=true)

def method (teacher : Person) (tilt spices : Bool) :=
  teacher = «rav-aha-bardela» ∧ (spices=false → tilt=true)

theorem ruleOut (t s : Bool) (h : clues «rav-sheshet» true false t s) :
    t=false ∧ s=false := by
  simp [clues] at h
  grind

theorem incompatibility (t s : Bool) (h : clues «rav-sheshet» true false t s) :
    ¬ method «rav-aha-bardela» t s := by
  obtain ⟨rfl,rfl⟩ := ruleOut t s h
  simp [method]

theorem recover (c b : Bool) :
    (∃ t s, clues «rav-sheshet» c b t s ∧ method «rav-aha-bardela» t s) ↔ c=false ∨ b=true := by
  cases c <;> cases b <;> simp [Bool.exists_bool,clues,method]

theorem tiltAlternative (t s : Bool) :
    clues «rav-sheshet» false false t s ∧ method «rav-aha-bardela» t s ↔ t=true ∧ s=false := by
  cases t <;> cases s <;> simp [clues,method]

theorem spiceAlternative (t s : Bool) :
    clues «rav-sheshet» true true t s ∧ method «rav-aha-bardela» t s ↔ t=false ∧ s=true := by
  cases t <;> cases s <;> simp [clues,method]

theorem noConverse :
    ∃ t s, clues «rav-sheshet» false true t s ∧ t=false ∧ s=false := by
  exact ⟨false,false,by simp [clues]⟩

end Talmud.PestleEvidence
