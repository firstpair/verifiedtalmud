import VerifiedTalmud.Catalog

namespace Talmud.HoofCounterexample
open Catalog
set_option autoImplicit false

/- Number of hoof parts is the proposed classifier, not a measurement protocol. -/
def hoofTest (young dam : Nat) := dam = 4 ∧ (young = 4 ∨ young = 8)

def objection (p : Person) (young dam : Nat) (impure : Prop) :=
  p = «rav-achadvoi-b-ami» ∧ impure ∧ ¬hoofTest young dam

theorem extension_fails :
    objection «rav-achadvoi-b-ami» 8 8 True ∧ hoofTest 8 4 := by
  simp [objection,hoofTest]

def maternal (p : Person) (nonKosher : Prop) := p = «rav-nahman-b-yitzhak» ∧ nonKosher

theorem no_classifier :
    ¬∃ f : Nat → Nat → Prop, ∀ nonKosher : Prop,
      f 4 4 ↔ maternal «rav-nahman-b-yitzhak» nonKosher := by
  rintro ⟨f,a⟩
  have x := a True
  have y := a False
  simp [maternal] at x y
  exact y x

end Talmud.HoofCounterexample
