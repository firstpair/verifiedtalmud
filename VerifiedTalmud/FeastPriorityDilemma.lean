import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 12a:8. Rav and Shmuel disagree on the wisdom of courting distant subjects before local ones.
MODEL: Without assigning sides, compare the argument that locals can be appeased later with the contrary need for local support in case of revolt. Test the remote-first order under each rationale.
-/
namespace Talmud.FeastPriorityDilemma
open Catalog

def test (v w : Person) (m l r s : Prop) := v=«rav» ∧ w=«shmuel-(amora)» ∧ ((m ∧ l) ∨ (¬m ∧ ¬(r ∧ s)))

def attribution8 : List String := ["(שם,", "ה)", "ובמלאות", "הימים", "האלה", "וגו'", "רב", "ושמואל", "חד", "אמר", "מלך", "פיקח", "היה", "וחד", "אמר", "מלך", "טיפש", "היה", "מאן", "דאמר", "מלך", "פיקח", "היה", "שפיר", "עבד", "דקריב", "רחיקא", "ברישא", "דבני", "מאתיה", "כל", "אימת", "דבעי", "מפייס", "להו", "ומאן", "דאמר", "טיפש", "היה", "דאיבעי", "ליה", "לקרובי", "בני", "מאתיה", "ברישא", "דאי", "מרדו", "ביה", "הנך", "הני", "הוו", "קיימי", "בהדיה"]

def participant (p : Person) : Bool :=
  if p = «ahasuerus» then decide ((attribution8.drop 10).take 4 = ["מלך", "פיקח", "היה", "וחד"]) else
  false

theorem criterion (l r s : Prop) :
    (participant «ahasuerus» = true) ∧
    (test «rav» «shmuel-(amora)» True l r s ∧ ¬test «rav» «shmuel-(amora)» False l r s ↔ l ∧ r ∧ s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (l r : Prop) :
    (participant «ahasuerus» = true) ∧
    (test «rav» «shmuel-(amora)» False l r False ∧ ¬test «rav» «shmuel-(amora)» False l r True ↔ r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.FeastPriorityDilemma
