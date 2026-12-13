import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 3:6:2. Flax failure and hot wind appear in distinct reports of reasons to sound the shofar.
MODEL: Each report supplies a sufficient condition. Compare the consequences for a schedule, leaving other causes open.
-/
namespace Talmud.IndependentAlarms
open Catalog

def respects (v : Person) (flax wind alarm : Nat → Prop) :=
  ∀ i, (if v=«rabbi-yose-b-chanina» then flax i else wind i) → alarm i

theorem combination (f w a : Nat → Prop) :
    (respects «rabbi-yose-b-chanina» f w a ∧ respects «rabbi-yonatan» f w a) ↔
    ∀ i, f i ∨ w i → a i := by
  simp [respects,«rabbi-yose-b-chanina»,«rabbi-yonatan»]; grind

theorem subsumes (f w : Nat → Prop) :
    (∀ a, respects «rabbi-yose-b-chanina» f w a → respects «rabbi-yonatan» f w a) ↔
    ∀ i, w i → f i := by
  simp [respects,«rabbi-yose-b-chanina»,«rabbi-yonatan»]
  constructor
  · intro h; exact h f (fun _ => id)
  · intro h a g i wi; exact g i (h i wi)

end Talmud.IndependentAlarms
