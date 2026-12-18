import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 64b:16-17. Ḥanina expects an immediate sign. Assi cites Shmuel to challenge its necessity and the rejoinder distinguishes an exceptional case.
MODEL: Compare the proposed explanation of a later sign under immediate-evidence and exception-permitting tests, holding later observation fixed.
-/
namespace Talmud.DelayedEvidenceInference
open Catalog

def test (v : Person) (initial exceptionApplies : Prop) := v=«rabbi-chanina-b-chama» ∧ initial ∨ v=«rabbi-assi» ∧ (initial ∨ exceptionApplies)

def attribution17 : List String := ["ר'", "חנינא", "אמר", "טמאה", "דאם", "איתא", "דהוה", "דם", "בתולים", "מעיקרא", "הוי", "אתי", "ורבי", "אסי", "אמר", "טהורה", "דילמא", "אתרמי", "ליה", "כדשמואל", "דאמר", "שמואל", "יכולני", "לבעול", "כמה", "בעילות", "בלא", "דם", "ואידך", "שאני", "שמואל", "דרב", "גובריה"]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution17.drop 19).take 1 = ["כדשמואל"]) else
  false

theorem criterion (i e : Prop) :
    (participant «shmuel-(amora)» = true) ∧
    (test «rabbi-assi» i e ∧ ¬test «rabbi-chanina-b-chama» i e ↔ e ∧ ¬i) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-chanina-b-chama»,«rabbi-assi»] at * <;> grind

theorem boundary (e : Prop) :
    (participant «shmuel-(amora)» = true) ∧
    ((∀ i : Prop, test «rabbi-chanina-b-chama» i e ↔ test «rabbi-assi» i e) ↔ ¬e) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    simpa [test,«rabbi-chanina-b-chama»,«rabbi-assi»] using h False
  · intro h i
    simp [test,«rabbi-chanina-b-chama»,«rabbi-assi»,h]

end Talmud.DelayedEvidenceInference
