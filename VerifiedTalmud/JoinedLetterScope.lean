import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:3:16. Rabbi Yoḥanan’s reported reconciliation distinguishes letters joined below from letters joined above.
MODEL: For the resolved forms only, compare a text composed of joined pairs with the requirement that no join be at the top. The final examples remain open.
-/
namespace Talmud.JoinedLetterScope
open Catalog

def test (v : Person) (bottom top : Nat) := v=«rabbi-yochanan-b-napacha» ∧ 0<bottom+top ∧ top=0

theorem criterion (b t c d : Nat) (h : 0<b+t) (k : 0<c+d) :
    test «rabbi-yochanan-b-napacha» (b+c) (t+d) ↔ test «rabbi-yochanan-b-napacha» b t ∧ test «rabbi-yochanan-b-napacha» c d := by
  simp [test] at * <;> grind

theorem boundary (b t k : Nat) (h : k≤t) (q : 0<b+t) :
    test «rabbi-yochanan-b-napacha» (b+k) (t-k) ↔ k=t := by
  simp [test] at * <;> grind

end Talmud.JoinedLetterScope
