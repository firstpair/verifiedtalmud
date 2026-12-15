import VerifiedTalmud.Catalog
/-! 76a:8–9. Use the ranking assumed in the objection. Treat both penalties as legal classifications in the comparison. Apply the two assignments to the example of his own relatives. A single common penalty cannot represent both. -/
namespace Talmud.TheCounterexampleFromHisOwnRelatives
open Catalog

def paragraph8 : List String := ["למ\"ד", "סקילה", "חמורה", "איכא", "למיפרך", "מה", "להוא", "שכן", "אמו", "בסקילה", "תאמר", "בהיא", "שאמה", "בשרפה"]
def paragraph9 : List String := ["ועוד", "בתה", "בשרפה", "וכלתה", "בסקילה", "הוא", "בעצמו", "יוכיח", "דבתו", "בשרפה", "וכלתו", "בסקילה"]

def words : List String := paragraph8 ++ paragraph9
inductive Category where | daughter | daughterInLaw deriving DecidableEq
inductive Penalty where | burning | stoning deriving DecidableEq
abbrev assigned : Category → Penalty | .daughter => .burning | .daughterInLaw => .stoning

theorem textualCase (c : Category) :
    ((words.drop 0).take 3 = ["למ\"ד", "סקילה", "חמורה"] ∧
     (words.drop 14).take 5 = ["ועוד", "בתה", "בשרפה", "וכלתה", "בסקילה"]) ∧
    (assigned c = .stoning ↔ c = .daughterInLaw) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 19).take 7 = ["הוא", "בעצמו", "יוכיח", "דבתו", "בשרפה", "וכלתו", "בסקילה"]) ∧
    (¬ ∃ p, ∀ c, assigned c = p) := by
  refine ⟨by decide, ?_⟩
  intro h; obtain ⟨p, e⟩ := h; exact (by decide : assigned .daughter ≠ assigned .daughterInLaw) ((e _).trans (e _).symm)

end Talmud.TheCounterexampleFromHisOwnRelatives
