import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 2a:6. Rabbi Meir prefers abstention and Rabbi Yehuda praises fulfillment in the designated-gift case.
MODEL: Fix the form to which the passage limits this comparison. Test the two proposed best outcomes only.
-/
namespace Talmud.VowPreferences
open Catalog

def test (v : Person) (pledge fulfilled : Prop) := (v=«rabbi-meir» ∧ ¬pledge) ∨ (v=«rabbi-yehudah-b-ilai» ∧ pledge ∧ fulfilled)

theorem neither (p f : Prop) :
    ¬test «rabbi-meir» p f ∧ ¬test «rabbi-yehudah-b-ilai» p f ↔ p ∧ ¬f := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem contrast (f : Prop) :
    (∀ p, test «rabbi-meir» p f ↔ ¬test «rabbi-yehudah-b-ilai» p f) ↔ f := by
  constructor
  · intro h; have k:=h True; simpa [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] using k
  · intro h p; simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,h]

end Talmud.VowPreferences
