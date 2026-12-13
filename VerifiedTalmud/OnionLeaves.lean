import VerifiedTalmud.Catalog

namespace Talmud.OnionLeaves
open Catalog
set_option autoImplicit false

/-! Positive indications only. This witness has the negative
אינן, unlike the citation in Babylonian Nedarim 58a. -/
inductive Test where | color | pulling
def source : Test → Option Person
  | .color => none
  | .pulling => some «rabbi-hanina-b-antigonos»

def indicated (t : Test) (dark pulls : Prop) :=
  match t with
  | .color => dark
  | .pulling => ¬ pulls

theorem agree (d p : Prop) :
    (∀ t, indicated t d p) ↔ d ∧ ¬p := by
  constructor
  · exact fun h => ⟨h .color,h .pulling⟩
  · rintro ⟨d,p⟩ t
    cases t <;> assumption

theorem mismatch (d p : Prop) :
    ¬(indicated .color d p ↔ indicated .pulling d p) ↔ (d ↔ p) := by
  simp [indicated]
  <;> grind

theorem attribution (t : Test) (d : Prop) :
    (indicated t d False ∧ ¬ indicated t d True) ↔
      source t = some «rabbi-hanina-b-antigonos» := by
  cases t <;> simp [indicated,source]

/-- Distinguish a broad majority test from the qualification at Arbel. -/
def permits (p : Person) (old fresh : Nat) (bent : Prop) :=
  old < fresh ∧ (p = «rav-zera» ∨ (p = «rabbi-abahu» ∧ bent))

theorem arbel (x y : Nat) (b : Prop) :
    permits «rav-zera» x y b ∧ ¬permits «rabbi-abahu» x y b ↔
    2*x < x+y ∧ ¬b := by
  have h : «rabbi-abahu» ≠ «rav-zera» := by decide
  simp [permits,h]
  grind

theorem growth_alone (x : Nat) :
    ∀ y, x < y → ¬ permits «rabbi-abahu» x y False := by
  intro y _
  exact fun h => h.2.elim (by decide) And.right

end Talmud.OnionLeaves
