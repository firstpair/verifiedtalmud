import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 82b:5. The verse answers the tribes’ maternal ancestry argument by tracing Pinehas through Elazar to Aaron.
MODEL: Compare a paternal chain of two parent links with an independently alleged maternal grandfather. Assume one generation per link without identifying the latter grandfather.
-/
namespace Talmud.PinehasPaternalLine
open Catalog

def test (v : Person) (ancestor : Person) (child father grandfather : Nat) := v=«pinchas» ∧ ancestor=«aaron» ∧ child=father+1 ∧ father=grandfather+1

theorem criterion (c f g : Nat) (_h : test «pinchas» «aaron» c f g) :
    ∀ m, c=m+1 → m=g+1 := by
  simp [test,«pinchas»,«aaron»] at * <;> grind

theorem boundary (c f g : Nat) (_h : test «pinchas» «aaron» c f g) (m n : Nat) (_k : c=m+1) :
    m=n+1 ↔ n=g := by
  simp [test,«pinchas»,«aaron»] at * <;> grind

end Talmud.PinehasPaternalLine
