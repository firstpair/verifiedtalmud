import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 7b:3-9. The Gemara reconciles Rav Sheshet’s origin rule with bee honey by invoking Rabbi Yaakov’s narrow exception.
MODEL: Restrict to nonkosher sources in the argument. Compare the exception with the objection based on external origin. No physiological or medical claims.
-/
namespace Talmud.HoneyException
open Catalog

def test (v : Person) (honey modified : Prop) := v=«rav-sheshet» ∧ honey ∧ ¬modified

theorem divergence (h m carried : Prop) (_a : h → carried) :
    (carried ∧ ¬test «rav-sheshet» h m) ↔ carried ∧ (¬h ∨ m) := by
  simp [test] at * <;> grind

theorem insufficiency :
    ¬∃ f : Prop → Prop, ∀ h m : Prop, (test «rav-sheshet» h m ↔ f True) := by
  rintro ⟨f,k⟩; have a:=k True False; have b:=k True True; simp [test] at a b; exact b a

end Talmud.HoneyException
