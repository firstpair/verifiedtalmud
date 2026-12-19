import VerifiedTalmud.Catalog
/-! 54b:1. Embracing. Disgraced. -/
namespace Talmud.CherubsEmbracing
open Catalog

def words : List String := ["כאיש", "המעורה", "בלוייה", "שלו", "אמר", "ריש", "לקיש", "בשעה", "שנכנסו", "נכרים", "להיכל", "ראו", "כרובים", "המעורין", "זה", "בזה", "הוציאון", "לשוק", "ואמרו", "ישראל", "הללו", "שברכתן", "ברכה", "וקללתן", "קללה", "יעסקו", "בדברים", "הללו", "מיד", "הזילום", "שנאמר", "(איכה", "א,", "ח)", "כל", "מכבדיה", "הזילוה", "כי", "ראו", "ערותה"]

abbrev disgraced5448 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 5 = ["ראו", "כרובים", "המעורין", "זה", "בזה"]) ∧
    (disgraced5448 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 34).take 6 = ["כל", "מכבדיה", "הזילוה", "כי", "ראו", "ערותה"]) ∧
    (disgraced5448 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CherubsEmbracing
