import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 21b:2-4. Rava distributes the two traditions across authorities whereas Abaye’s attribution raises a conflict within Rabbi’s position.
MODEL: Suppose one report requires immersion of the basin while the other permits the relevant interruption. Under a common authority require agreement unless d supplies a contextual distinction. Model the objection only.
-/
namespace Talmud.BasinAttributionPuzzle
open Catalog

def test (v : Person) (i j d : Prop) := v=«rava» ∨ (v=«abaye» ∧ (d ∨ (i ↔ j)))

def attribution3 : List String := ["בשלמא", "לרבא", "דמוקים", "לההיא", "כרבי", "אלעזר", "ברבי", "שמעון", "הא", "כרבי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((attribution3.drop 4).take 4 = ["כרבי", "אלעזר", "ברבי", "שמעון"]) else
  if p = «rabi» then decide ((attribution3.drop 8).take 2 = ["הא", "כרבי"]) else
  false

theorem criterion (i j d : Prop) :
    (participant «rabbi-elazar-b-shimon» = true ∧
     participant «rabi» = true) ∧
    (test «rava» i j d ∧ ¬test «abaye» i j d ↔ ¬d ∧ ¬(i ↔ j)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«abaye»] at * <;> grind

theorem boundary (i j : Prop) :
    (participant «rabbi-elazar-b-shimon» = true ∧
     participant «rabi» = true) ∧
    ((test «abaye» i j False ↔ ¬test «abaye» (¬i) j False) ∧ test «abaye» i j True) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«abaye»] at * <;> grind

end Talmud.BasinAttributionPuzzle
