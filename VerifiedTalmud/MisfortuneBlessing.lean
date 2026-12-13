import VerifiedTalmud.Catalog

namespace Talmud.MisfortuneBlessing
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 6:3:1–2.
MODELING: The Gemara distinguishes the response to loss from blessing before eating. Compare only consumption under the anonymous rule with Judah’s exclusion of a kind of curse. Treat classification as a separate input and do not assign him a view on witnessing loss. -/

def consumption (p : Option Person) (eat curse : Prop) :=
  eat ∧ ¬(p=some «rabbi-yehudah-b-ilai» ∧ curse)
def occasions (loss eat : Bool) := loss.toNat + eat.toNat

theorem split (e c : Prop) :
    (consumption none e c ∧ ¬consumption (some «rabbi-yehudah-b-ilai») e c) ↔ e ∧ c := by
  unfold consumption
  grind

theorem ambiguity (l e : Bool) :
    occasions l e=1 ↔ l≠e := by
  cases l <;> cases e <;> decide

theorem countInsufficient :
    ¬∃ f : Nat → Prop, ∀ l e : Bool,
      f (occasions l e) ↔ consumption (some «rabbi-yehudah-b-ilai») (e=true) False := by
  rintro ⟨f,h⟩
  have a := h false true
  have b := h true false
  simp [occasions,consumption] at a b
  contradiction

end Talmud.MisfortuneBlessing
