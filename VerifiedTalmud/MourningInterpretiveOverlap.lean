import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 27b:16-17. Rav Yehuda identifies a childless death and Rav Huna a repeated transgression as the object of lament.
MODEL: Treat these as predicates, not rival decisions on mourning obligations. Count occurrences of one offense. Apparent license is distinguished from actual permission.
-/
namespace Talmud.MourningInterpretiveOverlap
open Catalog

def test (v : Person) (c n : Nat) := v=«rav-yehudah-b-yechezkel» ∧ c=0 ∨ v=«rav-huna» ∧ n≥2

def attribution16 : List String := ["(ירמיהו", "כב,", "י)", "בכו", "בכו", "להולך", "אמר", "רב", "יהודה", "להולך", "בלא", "בנים", "רבי", "יהושע", "בן", "לוי", "לא", "אזל", "לבי", "אבלא", "אלא", "למאן", "דאזיל", "בלא", "בני", "דכתיב", "בכו", "בכו", "להולך", "כי", "לא", "ישוב", "עוד", "וראה", "את", "ארץ", "מולדתו", "רב", "הונא", "אמר", "זה", "שעבר", "עבירה", "ושנה", "בה"]

def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((attribution16.drop 0).take 3 = ["(ירמיהו", "כב,", "י)"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution16.drop 12).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  false

theorem criterion (c n : Nat) :
    (participant «jeremiah» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    ((test «rav-yehudah-b-yechezkel» c n ↔ test «rav-huna» c n) ↔ (c=0 ∧ n≥2 ∨ c>0 ∧ n<2)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yehudah-b-yechezkel»,«rav-huna»] at * <;> grind

theorem boundary (c n : Nat) :
    (participant «jeremiah» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (test «rav-yehudah-b-yechezkel» c n ∧ ¬test «rav-huna» c n ∧ test «rav-huna» c (n+1) ↔ c=0 ∧ n=1) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yehudah-b-yechezkel»,«rav-huna»] at * <;> grind

end Talmud.MourningInterpretiveOverlap
