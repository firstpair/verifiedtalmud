import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 116b:7-8. Rav Huna requires payment on the uncertain reply while Rav Nahman’s exemption is distinguished from an oath case.
MODEL: A fixed claim met with uncertainty, treating an outstanding oath issue as the stated exception to Rav Nahman’s ordinary position.
-/
namespace Talmud.UncertainDebtOath
open Catalog

def test (v : Person) (o p : Prop) := (v=«rav-huna» ∧ p) ∨ (v=«rav-nachman-b-yaakov» ∧ (p ↔ o))

def attribution7 : List String := ["לימא", "תהוי", "תיובתא", "דר\"נ", "דאיתמר", "מנה", "לי", "בידך", "והלה", "אומר", "איני", "יודע", "רב", "הונא", "ורב", "יהודה", "אמרי", "חייב", "ר\"נ", "ור'", "יוחנן", "אמרי", "פטור"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution7.drop 14).take 2 = ["ורב", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution7.drop 19).take 2 = ["ור'", "יוחנן"]) else
  false

theorem criterion (o p : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (test «rav-huna» o p ∧ test «rav-nachman-b-yaakov» o p ↔ o ∧ p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (o p : Prop) (h : test «rav-nachman-b-yaakov» o p) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((test «rav-huna» o (¬p) ↔ ¬o) ∧ test «rav-nachman-b-yaakov» (¬o) (¬p)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.UncertainDebtOath
