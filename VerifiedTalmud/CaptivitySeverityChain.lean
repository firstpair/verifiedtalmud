import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 8b:2-4. Rabbi Yohanan orders the four hardships in Jeremiah, with captivity last.
MODEL: Use increasing ordinal ranks for death, sword, famine and captivity. Integer gaps measure order only, not amounts of suffering.
-/
namespace Talmud.CaptivitySeverityChain
open Catalog

def test (v : Person) (d s f c : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (d<s ∧ s<f ∧ f<c)

theorem criterion (d s f c : Nat) (h : test «rabbi-yochanan-b-napacha» d s f c) :
    3≤c-d ∧ 2≤c-s ∧ 1≤c-f := by
  simp [test] at * <;> grind

theorem boundary (d s f c : Nat) (h : test «rabbi-yochanan-b-napacha» d s f c) :
    c-d=3 ↔ s=d+1 ∧ f=s+1 ∧ c=f+1 := by
  simp [test] at * <;> grind

end Talmud.CaptivitySeverityChain
