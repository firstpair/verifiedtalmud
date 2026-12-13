import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 76a:3-5. Rabbi Natan agrees on pulling a ship but requires a transfer document in addition to delivery of a note.
MODEL: Assume the ordinary physical act appropriate to each item and vary only the extra writing.
-/
namespace Talmud.InstrumentTransfer
open Catalog

def test (v : Person) (ship physical writing : Prop) := physical ∧ (ship ∨ writing ∨ v≠«rabbi-natan-habavli»)

theorem compare (p w : Prop) :
    (test «rabbi-natan-habavli» True p w ∧ ¬test «rabbi-natan-habavli» False p w) ↔ p ∧ ¬w := by
  simp [test] at * <;> grind

theorem necessity (s w : Prop) :
    (test «rabbi-natan-habavli» s True w ↔ test «rabbi-natan-habavli» s False w) ↔ ¬s ∧ ¬w := by
  simp [test] at * <;> grind

end Talmud.InstrumentTransfer
