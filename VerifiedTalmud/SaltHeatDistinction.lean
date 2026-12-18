import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 97b:4-6. The objection distinguishes Shmuel’s comparison for salting from his explicit cooking analogy for pickling.
MODEL: Model the proposed contrast of heat with cooking. In this comparison cooked entails a blanket restriction, roasted does not. Model a lexical contrast as an additional premise, not a logical necessity of ordinary language.
-/
namespace Talmud.SaltHeatDistinction
open Catalog

def test (v : Person) (c p b : Prop) := v=«shmuel-(amora)» ∧ (p ∧ (c → ¬p) ∧ (b ↔ c))

def attribution4 : List String := ["א\"ל", "רב", "אחא", "בר", "רב", "לרבינא", "מאי", "דעתיך", "דאמר", "שמואל", "מליח", "הרי", "הוא", "כרותח", "כבוש", "הרי", "הוא", "כמבושל"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-rav-bavli» then decide ((attribution4.drop 1).take 4 = ["רב", "אחא", "בר", "רב"]) else
  if p = «ravina-(i)» then decide ((attribution4.drop 5).take 1 = ["לרבינא"]) else
  false

theorem criterion (c p b : Prop) (q : test «shmuel-(amora)» c p b) :
    (participant «rav-aha-b-rav-bavli» = true ∧
     participant «ravina-(i)» = true) ∧
    (¬b ∧ ¬c ∧ ¬test «shmuel-(amora)» True p b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (p b : Prop) :
    (participant «rav-aha-b-rav-bavli» = true ∧
     participant «ravina-(i)» = true) ∧
    ((∃ c : Prop, test «shmuel-(amora)» c p b) ↔ p ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨c,h⟩
    simp [test] at h
    grind
  · intro h
    exact ⟨False, by simp [test] <;> grind⟩

end Talmud.SaltHeatDistinction
