import VerifiedTalmud.SanctityLabels

namespace Talmud.PriestGrounds
open Catalog

/- SOURCE: Jerusalem Talmud Makkot 3:1:1.
MODELING: The anonymous Jerusalem passage distinguishes two overlapping status pairs in the priestly class. Compare the coarser class names of Sanhedrin 53b:1–4. Judah supplies the Bavli label switch only, never the anonymous Jerusalem counts. True selects widow plus divorcee, false divorcee plus halitzah. -/

def grounds (pair : Bool) := if pair then 2 else 1
def label (p : Option Person) (pair : Bool) :=
  SanctityLabels.sanctity p (0<grounds pair)

theorem sameLabel (x y : Bool) :
    label (some «rabbi-yehudah-b-ilai») x ↔ label (some «rabbi-yehudah-b-ilai») y := by
  cases x <;> cases y <;> simp [label,grounds,SanctityLabels.sanctity]

theorem cannotRecover :
    ¬∃ f : Prop → Prop → Nat, ∀ b,
      f (label none b) (label (some «rabbi-yehudah-b-ilai») b) = grounds b := by
  rintro ⟨f,h⟩
  have a := h true
  have b := h false
  simp [label,grounds,SanctityLabels.sanctity] at a b
  omega

theorem excess (a b : Nat) : a*grounds true + b*grounds false - (a+b) = a := by
  simp [grounds]
  omega

end Talmud.PriestGrounds
