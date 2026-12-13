import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 20a:15. Eliezer assigns sale proceeds to maintenance. Joshua
directs suitable animals and proceeds to offerings instead.
MODEL: account for both animals and cash at common ideal sale values.
-/
namespace Talmud.TempleProceeds
open Catalog

def assign (v : Person) (male female other upkeep offering : Nat) :=
  (v = «rabbi-eliezer-b-hyrcanus» ∧ upkeep=other+male+female ∧ offering=0) ∨
  (v = «rabbi-yehoshua-b-hananyah» ∧ upkeep=other ∧ offering=male+female)

theorem movement (m f o u a v b : Nat)
    (h : assign «rabbi-eliezer-b-hyrcanus» m f o u a)
    (k : assign «rabbi-yehoshua-b-hananyah» m f o v b) :
    u+a = v+b ∧ u-v = m+f ∧ (u=v ↔ m=0 ∧ f=0) := by
  simp [assign,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at *
  omega

theorem indistinguishable (m f o x y : Nat) :
    (∀ u b, assign «rabbi-yehoshua-b-hananyah» m f o u b ↔
      assign «rabbi-yehoshua-b-hananyah» x y o u b) ↔ m+f=x+y := by
  simp [assign,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»]
  constructor
  · intro h
    have a := h o (m+f)
    grind
  · intro h
    simp [h]

theorem directUse (v o : Nat) (pos : 0<v) :
    ∃ a b, assign «rabbi-yehoshua-b-hananyah» v 0 o a b ∧
      assign «rabbi-yehoshua-b-hananyah» 0 v o a b ∧ v ≠ 0 := by
  exact ⟨o,v,Or.inr ⟨rfl,rfl,by omega⟩,Or.inr ⟨rfl,rfl,by omega⟩,by omega⟩

end Talmud.TempleProceeds
