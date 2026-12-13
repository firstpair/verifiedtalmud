import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 79a:5. Rav Naḥman reports Rabba bar Avuha’s explanation of why dye ingredients are treated differently before soaking.
MODEL: Assume a sample needs less than a small cloth. Use equivalent dye capacity and model preparation effort as an extra threshold.
-/
namespace Talmud.SoakingEffort
open Catalog

def worth (v : Person) (ready : Prop) (sample cloth amount : Nat) :=
  v=«rabbah-b-avuha» ∧ sample≤amount ∧ (ready ∨ cloth≤amount)

theorem interval (s c a : Nat) :
    (worth «rabbah-b-avuha» True s c a ∧ ¬worth «rabbah-b-avuha» False s c a) ↔ s≤a ∧ a<c := by
  simp [worth]; omega

theorem leastAddition (s c a d : Nat) (x : worth «rabbah-b-avuha» True s c a) :
    worth «rabbah-b-avuha» False s c (a+d) ↔ c-a≤d := by
  simp [worth] at *; omega

end Talmud.SoakingEffort
