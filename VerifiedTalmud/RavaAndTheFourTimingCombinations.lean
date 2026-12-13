import VerifiedTalmud.Catalog
/-! 135b:7. Take the two categories and the two stated day numbers as independent coordinates of Rava’s enumeration. An ordered pair identifies both coordinates uniquely, so the four cases are distinct. The two orderings of birth and immersion given for a household birth supply distinct day numbers within that category. No function of category alone can reproduce both. -/
namespace Talmud.RavaAndTheFourTimingCombinations
open Catalog

def words : List String := ["(אמר", "רבא)", "בשלמא", "לר'", "חמא", "משכחת", "לה", "יליד", "בית", "נימול", "לא'", "יליד", "בית", "נימול", "לח'", "מקנת", "כסף", "נימול", "לא'", "ומקנת", "כסף", "נימול", "לח'", "ילדה", "ואח\"כ", "הטבילה", "זהו", "יליד", "בית", "שנימול", "לאחד", "הטבילה", "ואח\"כ", "ילדה", "זהו", "יליד", "בית", "שנימול", "לח'"]

def times (purchased eighth : Bool) := (purchased, if eighth then 8 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא)"]) else
  false

theorem textualCase (p e q f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["יליד", "בית", "נימול", "לא'"] ∧
     (words.drop 11).take 4 = ["יליד", "בית", "נימול", "לח'"] ∧
     (words.drop 15).take 4 = ["מקנת", "כסף", "נימול", "לא'"] ∧
     (words.drop 19).take 4 = ["ומקנת", "כסף", "נימול", "לח'"]) ∧
    (times p e = times q f ↔ p = q ∧ e = f) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> cases q <;> cases f <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 23).take 3 = ["ילדה", "ואח\"כ", "הטבילה"] ∧
     (words.drop 31).take 3 = ["הטבילה", "ואח\"כ", "ילדה"]) ∧
    (¬ ∃ f : Bool → Nat, ∀ x, f false = (times false x).2) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.RavaAndTheFourTimingCombinations
