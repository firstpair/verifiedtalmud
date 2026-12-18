import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 49b:3. INTERPRETATION The cited exemplars are not required. Contrast strength recognized by peers and wealth recognized by townspeople. -/
namespace Talmud.LocalStanding
open Catalog

inductive Trait where | strength | wealth deriving DecidableEq
abbrev exemplar (p : Person) (t : Trait) :=
  (t = .strength ∧ (p = «abner» ∨ p = «yoav»)) ∨
  (t = .wealth ∧ (p = «rabbi-elazar-b-charsum» ∨ p = «rabbi-elazar-b-azaryah»))

def attribution3 : List String := ["על", "מנת", "שאני", "גבור", "אין", "אומרים", "כאבנר", "בן", "נר", "וכיואב", "בן", "צרויה", "אלא", "כל", "שחביריו", "מתיראים", "ממנו", "מפני", "גבורתו", "על", "מנת", "שאני", "עשיר", "אין", "אומרים", "כרבי", "אלעזר", "בן", "חרסום", "וכרבי", "אלעזר", "בן", "עזריה", "אלא", "כל", "שבני", "עירו", "מכבדים", "אותו", "מפני", "עושרו"]

def participant (p : Person) : Bool :=
  if p = «abner» then decide ((attribution3.drop 6).take 1 = ["כאבנר"]) else
  if p = «yoav» then decide ((attribution3.drop 9).take 1 = ["וכיואב"]) else
  if p = «rabbi-elazar-b-charsum» then decide ((attribution3.drop 25).take 4 = ["כרבי", "אלעזר", "בן", "חרסום"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((attribution3.drop 29).take 4 = ["וכרבי", "אלעזר", "בן", "עזריה"]) else
  if p = «ner-father-of-abner» then decide ((attribution3.drop 6).take 3 = ["כאבנר", "בן", "נר"]) else
  if p = «zeruiah» then decide ((attribution3.drop 9).take 3 = ["וכיואב", "בן", "צרויה"]) else
  false

theorem distinguish (p : Person) (x y : Trait) (h : exemplar p x) (k : exemplar p y) :
    (participant «abner» = true ∧
     participant «yoav» = true ∧
     participant «rabbi-elazar-b-charsum» = true ∧
     participant «rabbi-elazar-b-azaryah» = true ∧
     participant «ner-father-of-abner» = true ∧
     participant «zeruiah» = true) ∧
    (x = y) := by
  refine ⟨by decide, ?_⟩
  rcases h with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ <;> cases y <;> revert k <;> decide

theorem pair (t : Trait) : (participant «abner» = true ∧
     participant «yoav» = true ∧
     participant «rabbi-elazar-b-charsum» = true ∧
     participant «rabbi-elazar-b-azaryah» = true ∧
     participant «ner-father-of-abner» = true ∧
     participant «zeruiah» = true) ∧
    ((exemplar «abner» t ↔ exemplar «yoav» t) ∧
    (exemplar «rabbi-elazar-b-charsum» t ↔ exemplar «rabbi-elazar-b-azaryah» t) ∧ (exemplar «abner» t ↔ ¬exemplar «rabbi-elazar-b-charsum» t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LocalStanding
