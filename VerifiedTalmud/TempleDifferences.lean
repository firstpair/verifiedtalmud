import VerifiedTalmud.Catalog

namespace Talmud.TempleDifferences
open Catalog

/- SOURCE: Yoma 21b:7.
MODELING: Read Samuel bar Inaya’s list as five groups, treating ark, cover and cherubs together, and Urim and Tummim together. The answer distinguishes the presence of fire from its assistance. Count the remaining four categories as absent in the comparison. -/

def listCount (via : Person) (ark oracle total : Nat) :=
  via=«rebbi-samuel-b-inaya» ∧ 1≤ark ∧ 1≤oracle ∧ total=ark+oracle+3
def lack (via : Person) (present assists : Prop) :=
  via=«rebbi-samuel-b-inaya» ∧ (assists → present) ∧ ¬assists

theorem grouping (a u : Nat) :
    listCount «rebbi-samuel-b-inaya» a u 5 ↔ a=1 ∧ u=1 := by
  simp [listCount]
  omega

theorem reconciliation (p a : Prop) :
    (lack «rebbi-samuel-b-inaya» p a ∧ p) ↔ p ∧ ¬a := by
  unfold lack
  grind

theorem notPresence :
    ¬∃ f : Prop → Prop, ∀ p a, f (lack «rebbi-samuel-b-inaya» p a) ↔ p := by
  rintro ⟨f,h⟩
  have x := h True False
  have y := h False False
  simp [lack] at x y
  contradiction

end Talmud.TempleDifferences
