import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 79b:5-6. Rabbi Meir’s parchment practice allows the Gemara to reverse the proposed comparison in Rav’s statement.
MODEL: Hold the usual materials fixed. Test only whether a shared material could underlie the hypothetical reuse, setting aside the prohibition on downgrade.
-/
namespace Talmud.ParchmentDirection
open Catalog

def test (v : Person) (parchment alternate : Prop) := (v=«rav» ∧ alternate) ∨ (v=«rabbi-meir» ∧ parchment)

theorem ambiguity (p a : Prop) :
    (test «rav» p a ∨ test «rabbi-meir» p a) ∧ ¬test «rav» p a ↔ p ∧ ¬a := by
  simp [test,«rav»,«rabbi-meir»] at * <;> grind

theorem inference (p : Prop) :
    (∀ a, test «rav» p a ∨ test «rabbi-meir» p a → a) ↔ ¬p := by
  constructor
  · intro h; have k:=h False; simp [test] at k; exact k.2
  · intro h a; simp [test,h]; grind

end Talmud.ParchmentDirection
