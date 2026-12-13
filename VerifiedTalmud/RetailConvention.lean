import VerifiedTalmud.Catalog

namespace Talmud.RetailConvention
open Catalog

/- SOURCE: Jerusalem Talmud Demai 2:5:1.
MODELING: Meir makes exceptional sizes follow ordinary practice. Compare a dry-goods convention with the raw threshold of three qab in positive integral ticks per qab. Keep Yose’s separate en bloc exemption outside this test. -/

def wholesale (p : Option Person) (usual : Prop) (unit amount : Nat) :=
  (p=some «rabbi-meir» ∧ usual) ∨ (p=none ∧ 3*unit≤amount)

theorem distinction (u q : Nat) (t : Prop) :
    (wholesale (some «rabbi-meir») t u q ↔ wholesale none t u q) ↔
    ((t ∧ 3*u≤q) ∨ (¬t ∧ q<3*u)) := by
  unfold wholesale
  grind

theorem regroup (u x y : Nat) (t : Prop) :
    (wholesale (some «rabbi-meir») t u (x+y) ↔ wholesale (some «rabbi-meir») t u x) ∧
    ((wholesale none t u (x+y) ∧ ¬wholesale none t u x) ↔ x<3*u ∧ 3*u-x≤y) := by
  simp [wholesale]
  omega

theorem noAmountRule (u : Nat) :
    ¬∃ f : Nat → Prop, ∀ q t, f q ↔ wholesale (some «rabbi-meir») t u q := by
  rintro ⟨f,h⟩
  have a := h (3*u) True
  have b := h (3*u) False
  simp [wholesale] at a b
  contradiction

end Talmud.RetailConvention
