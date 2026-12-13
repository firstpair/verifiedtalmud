import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 14:3:9. Samuel, brother of Berekhiah, qualifies the exception for immersion for purity.
MODEL: Compare the stated exception with and without the no-delay condition. Single purposes only.
-/
namespace Talmud.ImmersionPurpose
open Catalog

def gate (report : Person) (qualified : Bool) (purity linger : Prop) :=
  report = «rebbi-samuel-the-brother-of-rebbi-berekhiah» ∧
    purity ∧ (qualified = true → ¬ linger)

theorem narrows (p l : Prop) :
    (gate «rebbi-samuel-the-brother-of-rebbi-berekhiah» false p l ∧
    ¬ gate «rebbi-samuel-the-brother-of-rebbi-berekhiah» true p l) ↔ p ∧ l := by
  simp [gate]; grind

theorem noInference :
    ¬ ∀ p l, ¬ gate «rebbi-samuel-the-brother-of-rebbi-berekhiah» true p l → ¬ p := by
  intro h
  exact h True True (by simp [gate]) trivial

end Talmud.ImmersionPurpose
