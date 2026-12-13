import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 72b:5. Abba Shaul refers to the husband’s presence. Shmuel’s interpretation includes the children’s presence.
MODEL: Compare the literal and extended presence tests with all other circumstances of the statement fixed.
-/
namespace Talmud.AbbaShaulPresenceScope
open Catalog

def test (v : Person) (husband children : Prop) := v=«abba-shaul» ∧ husband ∨ v=«shmuel-(amora)» ∧ (husband ∨ children)

theorem criterion (h c : Prop) :
    test «shmuel-(amora)» h c ∧ ¬test «abba-shaul» h c ↔ c ∧ ¬h := by
  simp [test,«abba-shaul»,«shmuel-(amora)»] at * <;> grind

theorem boundary (h : Prop) :
    (∀ c : Prop, test «abba-shaul» h c ↔ test «shmuel-(amora)» h c) ↔ h := by
  constructor
  · intro k
    simpa [test,«abba-shaul»,«shmuel-(amora)»] using k True
  · intro k c
    simp [test,«abba-shaul»,«shmuel-(amora)»,k]

end Talmud.AbbaShaulPresenceScope
