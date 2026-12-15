import VerifiedTalmud.Catalog
/-! 48a:13–14. The flags mark the lower and the upper sign. The lower can come before the upper but not the reverse, so either sign shows majority for them. The first flag marks that only the upper sign was seen, the second Rabbi Meir’s view. He doubts her majority then. -/
namespace Talmud.LowerSignBeforeTheUpper
open Catalog

def paragraph13 : List String := ["וחכ\"א", "או", "חולצת", "או", "מתיבמת", "מפני", "שאמרו", "אפשר", "לתחתון", "לבא", "עד", "שלא", "בא", "העליון", "אבל", "אי", "אפשר", "לעליון", "לבא", "עד", "שלא", "בא", "התחתון"]
def paragraph14 : List String := ["גמ׳", "אע\"פ", "שאי", "אפשר", "והלא", "בא", "בא", "לר'", "מאיר", "אע\"פ", "שאי", "אפשר", "לרבנן"]

def words : List String := paragraph13 ++ paragraph14
abbrev adult (lower upper : Bool) : Bool := lower || upper
abbrev meirDoubts (upperOnly meir : Bool) : Bool := upperOnly && meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 30).take 2 = ["לר'", "מאיר"]) else
  false

theorem textualCase (l u : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 9 = ["מפני", "שאמרו", "אפשר", "לתחתון", "לבא", "עד", "שלא", "בא", "העליון"]) ∧
    (adult l u = true ↔ l = true ∨ u = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> decide

theorem consequence (u m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 5 = ["שאי", "אפשר", "והלא", "בא", "בא"]) ∧
    (meirDoubts u m = true ↔ u = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases m <;> decide

end Talmud.LowerSignBeforeTheUpper
