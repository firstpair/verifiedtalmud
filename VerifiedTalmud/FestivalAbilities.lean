import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 2b:7. The reconstruction alternatively credited to Rava distinguishes appearance from rejoicing for the two single impairments.
MODEL: Restrict to the paired hearing and speech tests with no other exemption.
-/
namespace Talmud.FestivalAbilities
open Catalog

def test (v : Person) (appearance hear speak : Prop) := v=«rava» ∧ (hear ∨ speak) ∧ (appearance → hear ∧ speak)

theorem gap (h s : Prop) :
    (test «rava» False h s ∧ ¬test «rava» True h s) ↔ ¬(h ↔ s) := by
  simp [test] at * <;> grind

theorem both (h s : Prop) :
    (test «rava» True h s ∧ test «rava» False h s) ↔ h ∧ s := by
  simp [test] at * <;> grind

end Talmud.FestivalAbilities
