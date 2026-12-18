import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 103b:8. Samuel invokes Rabbi Meir’s wood precedent while his father supplies a leather cover to obtain consensus.
MODEL: Let l indicate leather and m selection of Meir. The precedent is sufficient for Meir, and the father’s reconstruction requires the cover regardless of authority. Test grounds rather than exhaustive validity.
-/
namespace Talmud.WoodenSandalConsensus
open Catalog

def test (v : Person) (l m : Prop) := (v=«shmuel-(amora)» ∧ m) ∨ (v=«avuha-di-shmuel» ∧ l)

def attribution8 : List String := ["סנדל", "של", "עץ:", "מאן", "תנא", "אמר", "שמואל", "ר\"מ", "היא", "דתנן", "הקיטע", "יוצא", "בקב", "שלו", "דברי", "ר\"מ", "ר'", "יוסי", "אוסר", "אבוה", "דשמואל", "אומר", "במחופה", "עור", "ודברי", "הכל:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution8.drop 14).take 2 = ["דברי", "ר\"מ"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution8.drop 16).take 3 = ["ר'", "יוסי", "אוסר"]) else
  false

theorem criterion (l m : Prop) :
    (participant «rabbi-meir» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (test «shmuel-(amora)» l m ∧ ¬test «avuha-di-shmuel» l m ↔ m ∧ ¬l) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«avuha-di-shmuel»] at * <;> grind

theorem boundary (l : Prop) :
    (participant «rabbi-meir» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (((test «shmuel-(amora)» l True ∨ test «avuha-di-shmuel» l True) ∧ (test «shmuel-(amora)» l False ∨ test «avuha-di-shmuel» l False)) ↔ l) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«avuha-di-shmuel»] at * <;> grind

end Talmud.WoodenSandalConsensus
