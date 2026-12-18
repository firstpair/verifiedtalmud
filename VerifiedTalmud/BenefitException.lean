import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 56b:10. Rabbi Elazar as reported by Rabbi Abbahu reads the eating formulas as extending to benefit unless specifically excepted.
MODEL: Compare only these formulas, treating an explicit exception as removal of this ground alone.
-/
namespace Talmud.BenefitException
open Catalog

def test (v : Person) (formula exception : Prop) := v=«rabbi-elazar-b-pedat» ∧ formula ∧ ¬exception

def attribution10 : List String := ["דא\"ר", "אבהו", "א\"ר", "אלעזר", "כל", "מקום", "שנאמר", "לא", "יאכל", "לא", "תאכל", "ולא", "תאכלו", "אחד", "איסור", "אכילה", "ואחד", "איסור", "הנאה", "עד", "שיפרט", "לך", "הכתוב", "כדרך", "שפרט", "לך", "בנבילה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution10.drop 0).take 2 = ["דא\"ר", "אבהו"]) else
  false

theorem split (f e : Prop) :
    (participant «rabbi-abahu» = true) ∧
    ((f ∧ ¬test «rabbi-elazar-b-pedat» f e) ↔ f ∧ e) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem scope (f e g : Prop) :
    (participant «rabbi-abahu» = true) ∧
    (test «rabbi-elazar-b-pedat» f (e ∨ g) ↔ test «rabbi-elazar-b-pedat» f e ∧ test «rabbi-elazar-b-pedat» f g) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.BenefitException
