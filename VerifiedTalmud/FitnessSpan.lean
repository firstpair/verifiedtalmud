import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 78b:19. The Gemara preserves compatibility with Rabbi Natan by requiring fitness to eat through both rites.
MODEL: Assume one continuous interval of fitness. Actual consumption is a different predicate.
-/
namespace Talmud.FitnessSpan
open Catalog

def test (v : Person) (start finish first last : Nat) := v=«rabbi-natan-habavli» ∧ start≤first ∧ last≤finish

theorem split (a b i j k : Nat) (h : i≤j) (k' : j≤k) :
    test «rabbi-natan-habavli» a b i k ↔ test «rabbi-natan-habavli» a b i j ∧ test «rabbi-natan-habavli» a b j k := by
  simp [test] at * <;> omega

theorem reserve (a b i j k : Nat) (h : test «rabbi-natan-habavli» a b i j) :
    test «rabbi-natan-habavli» (a+k) b i (j+k) ↔ k≤min (i-a) (b-j) := by
  simp [test] at * <;> omega

end Talmud.FitnessSpan
