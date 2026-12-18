import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 112b:4-5. Rabbi Yose bar Hanina transmits urgent exceptions to the objection against hearing witnesses in a litigant’s absence.
MODEL: Compare two possible scopes of summons and nonappearance s, broad g or restricted to travel t. Variables p and i are illness of claimant and witnesses. Treat the listed grounds as sufficient within this comparison.
-/
namespace Talmud.UrgentAbsentTestimony
open Catalog

def test (v : Person) (g s p i t : Prop) := v=«rabbi-yose-b-chanina» ∧ ((p ∨ i ∨ t) ∧ ((g ∨ ¬(p ∨ i)) → s))

def attribution4 : List String := ["אמר", "רב", "אשי", "א\"ר", "שבתאי", "מקבלין", "עדים", "שלא", "בפני", "בעל", "דין", "תהי", "בה", "ר'", "יוחנן", "וכי", "מקבלין", "עדים", "שלא", "בפני", "בעל", "דין"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution4.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-shabbetai» then decide ((attribution4.drop 3).take 2 = ["א\"ר", "שבתאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 13).take 2 = ["ר'", "יוחנן"]) else
  false

theorem criterion (s p i t : Prop) :
    (participant «rav-ashi» = true ∧
     participant «rabbi-shabbetai» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (test «rabbi-yose-b-chanina» False s p i t ∧ ¬test «rabbi-yose-b-chanina» True s p i t ↔ ¬s ∧ (p ∨ i)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (g s : Prop) :
    (participant «rav-ashi» = true ∧
     participant «rabbi-shabbetai» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (test «rabbi-yose-b-chanina» g s False False True ∧ ¬test «rabbi-yose-b-chanina» g s False False False ↔ s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.UrgentAbsentTestimony
