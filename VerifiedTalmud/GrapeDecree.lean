import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 17a:5–6. Distinguish Hillel’s initial position, participation in the joint decree, and public acceptance. The students are a later collective stage. -/
namespace Talmud.GrapeDecree
open Catalog

def pair (p : Person) := p = «hillel» ∨ p = «shammai»
def initial (p : Person) := p = «shammai»
def received (p : Person) (students : Bool) := pair p ∧ students = true

def attribution5 : List String := ["ואידך", "הבוצר", "לגת", "שמאי", "אומר", "הוכשר", "הלל", "אומר", "לא", "הוכשר", "א\"ל", "הלל", "לשמאי", "מפני", "מה", "בוצרין", "בטהרה", "ואין", "מוסקין", "בטהרה"]

def participant (p : Person) : Bool :=
  if p = «shammai» then decide ((attribution5.drop 3).take 1 = ["שמאי"]) else
  false

theorem joins (p : Person) :
    (participant «shammai» = true) ∧
    (pair p ∧ ¬ initial p ↔ p = «hillel») := by
  refine ⟨by decide, ?_⟩
  have h : «hillel» ≠ «shammai» := by decide
  unfold pair initial
  grind

theorem together (later : Bool) :
    received «hillel» later ∧ received «shammai» later ↔ later = true := by
  simp [received,pair]

theorem stages : initial «shammai» ∧ ¬ received «shammai» false ∧ ¬ initial «hillel» ∧ received «hillel» true := by
  unfold received initial pair
  decide

end Talmud.GrapeDecree
