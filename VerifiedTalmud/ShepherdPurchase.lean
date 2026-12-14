import VerifiedTalmud.Catalog

namespace Talmud.ShepherdPurchase
open Catalog

/- SOURCE: Bava Kamma 118b:22–24.
MODELING: Limit the alternatives for Yehuda to two animals or four or five. Do not infer a rule for three. -/

def large (size : Nat) := size=4 ∨ size=5

def strictCase (p : Person) (size : Nat) (domestic : Prop) := p=«rabbi-yehudah-b-ilai» ∧ domestic ∧ (size=4 ∨ size=5)

def lenient (p : Person) (size : Nat) (domestic : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (size=4 ∨ size=5 ∨ domestic ∧ size=2)

theorem distinguishingSales (size : Nat) (domestic : Prop) : lenient «rabbi-yehudah-b-ilai» size domestic ∧ ¬strictCase «rabbi-yehudah-b-ilai» size domestic ↔ large size ∧ ¬domestic ∨ domestic ∧ size=2 := by
  unfold large strictCase lenient at *
  grind

theorem resolutionByFour  : (∀ d : Prop, lenient «rabbi-yehudah-b-ilai» 4 d) ∧ ¬(∀ d : Prop, strictCase «rabbi-yehudah-b-ilai» 4 d) := by
  unfold lenient strictCase
  exact ⟨by grind, fun h => (h False).2.1⟩

end Talmud.ShepherdPurchase
