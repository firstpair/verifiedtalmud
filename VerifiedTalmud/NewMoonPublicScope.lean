import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 30b:6-7. Yoḥanan limits the later-service excuse for missing the New Moon mention to the communal setting.
MODEL: Test the three successive opportunities in the baraita. Require an available later service and leave other excuses open.
-/
namespace Talmud.NewMoonPublicScope
open Catalog

def test (v : Person) (publicPrayer : Prop) (missed last : Nat) := v=«rabbi-yochanan-b-napacha» ∧ publicPrayer ∧ missed+1≤last

theorem criterion (p : Prop) (m l : Nat) :
    test «rabbi-yochanan-b-napacha» p m l ∧ ¬test «rabbi-yochanan-b-napacha» p (m+1) l ↔ p ∧ l=m+1 := by
  simp [test] at * <;> grind

theorem boundary (m l : Nat) :
    test «rabbi-yochanan-b-napacha» True m l ∧ ¬test «rabbi-yochanan-b-napacha» False m l ↔ m<l := by
  simp [test] at * <;> grind

end Talmud.NewMoonPublicScope
