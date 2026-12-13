import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 85b:6. Rav Ḥilkiya bar Tovi worked alternating halves of a plot and is credited with a doubled yield.
MODEL: Adopt the English account of yearly alternation. Count plantings under repetition only. Do not infer a causal yield law.
-/
namespace Talmud.AlternatingPlot
open Catalog

def test (v : Person) (years front back : Nat) := v=«hilqiah-b-tobi» ∧ front=(years+1)/2 ∧ back=years/2

theorem balance (n f b : Nat) (h : test «hilqiah-b-tobi» n f b) :
    f+b=n ∧ (f=b ↔ n%2=0) := by
  simp [test] at * <;> omega

theorem phase (n m f b g c : Nat) (h : test «hilqiah-b-tobi» n f b) (k : test «hilqiah-b-tobi» m g c) :
    test «hilqiah-b-tobi» (n+m) (f+g) (b+c) ↔ n%2=0 ∨ m%2=0 := by
  simp [test] at * <;> omega

end Talmud.AlternatingPlot
