import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 11a:12. The report concerning Onkelos is reread as permitted goods valued at seventy Tyrian maneh rather than currency itself.
MODEL: Divide the goods into bed and utensils, taking the reported total as exact.
-/
namespace Talmud.MemorialValue
open Catalog

def test (v : Person) (bed utensils : Nat) := v=«onkelos» ∧ bed+utensils=70

def attribution12 : List String := ["ומה", "הם", "שורפין", "על", "המלכים", "מיטתן", "וכלי", "תשמישן", "ומעשה", "שמת", "ר\"ג", "הזקן", "ושרף", "עליו", "אונקלוס", "הגר", "שבעים", "מנה", "צורי", "והאמרת", "מה", "הן", "שורפין", "עליהם", "מיטתן", "וכלי", "תשמישן", "אימא", "בשבעים", "מנה", "צורי"]

def participant (p : Person) : Bool :=
  if p = «rabban-gamliel-hazaken-(i)» then decide ((attribution12.drop 10).take 2 = ["ר\"ג", "הזקן"]) else
  false

theorem range (b : Nat) :
    (participant «rabban-gamliel-hazaken-(i)» = true) ∧
    ((∃ u, test «onkelos» b u) ↔ b≤70) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨u,p⟩; simp [test] at p; omega
  · intro h; exact ⟨70-b,by simp [test]; omega⟩

theorem exchange (a b c d : Nat) (h : test «onkelos» a b) (k : test «onkelos» c d) :
    (participant «rabban-gamliel-hazaken-(i)» = true) ∧
    (a-c=d-b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.MemorialValue
