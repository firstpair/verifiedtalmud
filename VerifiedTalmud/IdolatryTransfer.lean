import VerifiedTalmud.Catalog

namespace Talmud.IdolatryTransfer
open Catalog
set_option autoImplicit false

def detached (p : Person) (history : List Bool) :=
  p = «rebbi-hananiah-b-rebbi-hillel» ∧ true ∈ history

theorem combine (a b : List Bool) :
    detached «rebbi-hananiah-b-rebbi-hillel» (a++b) ↔
    detached «rebbi-hananiah-b-rebbi-hillel» a ∨ detached «rebbi-hananiah-b-rebbi-hillel» b := by
  simp [detached]

theorem present_insufficient (f : Bool → Prop) :
    ¬∀ h : List Bool, detached «rebbi-hananiah-b-rebbi-hillel» (h ++ [false]) ↔ f false := by
  intro eq
  have a := eq []
  have b := eq [true]
  simp [detached] at a b
  exact a b

/- In the second baraita, only the object itself is assigned
   the stronger comparison. Two replies explain why something
   described as a covering could nevertheless receive that status. -/
def reading (p : Person) (integral worshipped : Prop) :=
  if p = «rebbi-jacob-from-kefar-hanan» then worshipped else integral

theorem accommodation (engraved worshipped : Prop) (h : ¬engraved)
    (fits : engraved ∨ reading «rebbi-jacob-from-kefar-hanan» engraved worshipped) :
    worshipped := by
  simpa [reading,h] using fits

theorem evidence_limit :
    ¬∃ f : Prop → Prop, ∀ a b : Prop,
      (a ∨ reading «rebbi-jacob-from-kefar-hanan» a b) → (f a ↔ b) := by
  rintro ⟨f,h⟩
  have x := h True True (.inl trivial)
  have y := h True False (.inl trivial)
  exact y.mp (x.mpr trivial)

end Talmud.IdolatryTransfer
