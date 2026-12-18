import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 21a:10-11. Rav Nahman bar Yitzhak reports the reversed question comparing the ninth with substitutes.
MODEL: Test whether exclusion from the altar alone suffices to remove the doubt, without identifying the interlocutor. Both exclusions are in place. Let d denote sufficiency, n and s residual doubts.
-/
namespace Talmud.NinthSubstitutionParallel
open Catalog

def test (v : Person) (d n s : Prop) := v=«rav-nahman-b-yitzhak» ∧ ((d → ¬n) ∧ (d → ¬s))

def attribution10 : List String := ["רב", "נחמן", "בר", "יצחק", "מתני", "לה", "הכי", "א\"ר", "אחא", "בריה", "דרב", "עזא", "בען", "במערבא", "המטיל", "מום", "בתשיעי", "של", "מעשר", "מהו", "א\"ל", "ותיבעי", "לך", "המטיל", "מום", "בתמורת", "בכור", "ומעשר"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-son-of-rav-azza» then decide ((attribution10.drop 8).take 4 = ["אחא", "בריה", "דרב", "עזא"]) else
  false

theorem criterion (d n s : Prop) (q : test «rav-nahman-b-yitzhak» d n s) (k : ¬(n ↔ s)) :
    (participant «rav-aha-son-of-rav-azza» = true) ∧
    (¬d ∧ test «rav-nahman-b-yitzhak» d s n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n s : Prop) :
    (participant «rav-aha-son-of-rav-azza» = true) ∧
    (test «rav-nahman-b-yitzhak» False n s ∧ ¬test «rav-nahman-b-yitzhak» True n s ↔ n ∨ s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.NinthSubstitutionParallel
