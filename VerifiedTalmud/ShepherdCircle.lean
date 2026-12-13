import VerifiedTalmud.Catalog
/-! Sukkah 52b:13. SOURCE: David at the center and three on each side.
MODEL: use finite lists for the two flanks. No order of proximity is inferred. -/
namespace Talmud.ShepherdCircle
open Catalog

def rightSide : List Person := [«adam»,«seth»,«metushelach»]
def leftSide : List Person := [«abraham»,«jacob»,«moses»]
def group := rightSide ++ [«king-david»] ++ leftSide

theorem split : rightSide.length = leftSide.length ∧ group.length = 7 ∧
    group.Nodup := by decide

theorem central (p : Person) :
    (p ∈ group ∧ p ∉ rightSide ∧ p ∉ leftSide) ↔ p = «king-david» := by
  constructor
  · rintro ⟨h,a,b⟩
    simp [group,a,b] at h
    exact h
  · rintro rfl
    decide

theorem opposed (p : Person) (h : p ∈ group) (n : p ≠ «king-david») :
    p ∈ rightSide ↔ p ∉ leftSide := by
  have dis : ∀ x ∈ rightSide, x ∉ leftSide := by
    simp [rightSide, leftSide]
    decide
  constructor
  · exact dis _
  · intro l
    simp [group,n,l] at h
    exact h

theorem distinction : «jesse» ∉ group ∧ «king-david» ∈ group := by decide

end Talmud.ShepherdCircle
