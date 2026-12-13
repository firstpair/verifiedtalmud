import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 2:6:4. Eleazar restricts the full-width row to a small field.
MODEL: Length in half-cubits, gap and bet rova in common area units. Treat the stated length as a minimum.
-/
namespace Talmud.MustardLength
open Catalog

def permits (v : Person) (length gap limit : Nat) :=
  v = «rabbi-elazar-b-pedat» ∧ 21 ≤ length ∧ gap < limit

theorem repair (n g b : Nat) : permits «rabbi-elazar-b-pedat» (n+1) g b ∧
    ¬ permits «rabbi-elazar-b-pedat» n g b ↔ n = 20 ∧ g < b := by
  simp [permits]
  omega

theorem noLength (g b : Nat) : (∀ n, ¬ permits «rabbi-elazar-b-pedat» n g b) ↔ b ≤ g := by
  simp [permits]
  exact ⟨fun h => h 21 (by decide), fun h _ _ => h⟩

end Talmud.MustardLength
