import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 112a:2-4. The Gemara distinguishes the second cup as disqualified rather than ordinary remainder, avoiding the objection from Rabbi Nehemiah.
MODEL: Fix the inside-then-outside sequence. Test only the remainder argument.
-/
namespace Talmud.MixedCups
open Catalog

def test (v : Person) (remaining outside : Prop) := v=«rabbi-nehemiyah» ∧ (remaining → outside)

def attribution4 : List String := ["סיפא", "אתאן", "לתנא", "קמא", "דרבי", "אלעזר", "ברבי", "שמעון", "דאמר", "כוס", "עושה", "דחוי", "לחבירו:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((attribution4.drop 4).take 4 = ["דרבי", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem pressure (r o : Prop) (h : test «rabbi-nehemiyah» r o) (k : ¬o) :
    (participant «rabbi-elazar-b-shimon» = true) ∧
    (¬r ∧ ¬test «rabbi-nehemiyah» True o) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem converse (o : Prop) :
    (participant «rabbi-elazar-b-shimon» = true) ∧
    ((test «rabbi-nehemiyah» True o ∧ test «rabbi-nehemiyah» False o) ↔ o) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.MixedCups
