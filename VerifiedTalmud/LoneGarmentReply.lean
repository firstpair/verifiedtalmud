import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 29b:5. Rabbi Yohanan’s one-shirt exception is cited alongside Rabbi Elazar’s distinction between wearing and storing.
MODEL: Test the two distinct replies to the challenge, not a merger of the calendars.
-/
namespace Talmud.LoneGarmentReply
open Catalog

def test (v : Person) (s : Prop) (n : Nat) := 0<n ∧ (v=«rabbi-yochanan-b-napacha» ∧ n=1 ∨ v=«rabbi-elazar-b-pedat» ∧ s)

theorem criterion (s : Prop) (n : Nat) :
    test «rabbi-yochanan-b-napacha» s n ∧ ¬test «rabbi-elazar-b-pedat» s n ↔ n=1 ∧ ¬s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (s : Prop) (n : Nat) :
    test «rabbi-elazar-b-pedat» s n ∧ ¬test «rabbi-yochanan-b-napacha» s n ↔ s ∧ 1<n := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.LoneGarmentReply
