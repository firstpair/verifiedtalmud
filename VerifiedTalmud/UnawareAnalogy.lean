import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 33a:7. Rav Naḥman bar Yitzḥak distinguishes an unintended ordinary act from inadvertent benefit involving consecrated oil.
MODEL: Compare these two examples alone, holding absence of intent fixed. No general law for inadvertent acts.
-/
namespace Talmud.UnawareAnalogy
open Catalog

def test (v : Person) (holy benefited : Prop) := v=«rav-nahman-b-yitzhak» ∧ holy ∧ benefited

theorem failure :
    ¬∃ rule : Prop → Prop, ∀ h, (rule False ↔ test «rav-nahman-b-yitzhak» h True) := by
  rintro ⟨f,k⟩; have a:=k True; have b:=k False; simp [test] at a b; contradiction

theorem gate (b : Prop) :
    (test «rav-nahman-b-yitzhak» True b ↔ test «rav-nahman-b-yitzhak» False b) ↔ ¬b := by
  simp [test] at * <;> grind

end Talmud.UnawareAnalogy
