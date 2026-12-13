import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 3:6:2. Eleazar’s discussion contrasts readings with and without caretaker authority.
MODEL: Follow the Hebrew פטור for the other-place case in the authority reading. Compare the same-place personal-use rule in §1.
-/
namespace Talmud.AmphoraAuthority
open Catalog

def liable (v : Person) (authority same personal : Prop) :=
  v=«rabbi-elazar-b-pedat» ∧ personal ∧ (¬authority ∨ same)

theorem separator (s p : Prop) :
    (liable «rabbi-elazar-b-pedat» False s p ∧ ¬liable «rabbi-elazar-b-pedat» True s p)
    ↔ p ∧ ¬s := by
  simp [liable]; grind

theorem stable (s p : Prop) :
    (∀ a, ¬liable «rabbi-elazar-b-pedat» a s p) ↔ ¬p := by
  simp [liable]
  constructor
  · intro h; specialize h False; grind
  · intro h; grind

end Talmud.AmphoraAuthority
