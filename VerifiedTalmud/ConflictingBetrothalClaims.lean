import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:2:6. Rabbi Haggai invokes the case where she asserts betrothal and he denies it.
MODEL: Model only the cited precedent. Each admission bars the declarant from the other’s relatives. Do not transfer the result automatically to the conditional agreement.
-/
namespace Talmud.ConflictingBetrothalClaims
open Catalog

def test (v : Person) (h m a f : Prop) := v=«rabbi-haggai» ∧ ((a ↔ h) ∧ (f ↔ m))

theorem criterion (h m a f : Prop) (q : test «rabbi-haggai» h m a f) :
    ¬a ∧ f ↔ ¬h ∧ m := by
  simp [test] at * <;> grind

theorem boundary (h m a f : Prop) (q : test «rabbi-haggai» h m a f) :
    test «rabbi-haggai» h (¬m) a (¬f) ∧ ¬test «rabbi-haggai» h (¬m) (¬a) (¬f) := by
  simp [test] at * <;> grind

end Talmud.ConflictingBetrothalClaims
