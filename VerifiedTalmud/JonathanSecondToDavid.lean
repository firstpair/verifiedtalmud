import VerifiedTalmud.Catalog
/-! 85a:1. Jonathan puts David first and himself immediately second in the proposed order. In the proposed pair only Jonathan son of Saul occupies the second position. -/
namespace Talmud.JonathanSecondToDavid
open Catalog

def words : List String := ["ובני", "בתירה", "ויונתן", "בן", "שאול", "רבן", "שמעון", "בן", "גמליאל", "הא", "דאמרן", "בני", "בתירה", "דאמר", "מר", "הושיבוהו", "בראש", "ומינוהו", "לנשיא", "עליהן", "יונתן", "בן", "שאול", "דקא\"ל", "לדוד", "(שמואל", "א", "כג,", "יז)", "ואתה", "תמלוך", "על", "ישראל", "ואני", "אהיה", "לך", "למשנה"]

def place (p : Person) : Nat := if p = «king-david» then 1 else if p = «jonathan1» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «jonathan1» then decide ((words.drop 20).take 3 = ["יונתן", "בן", "שאול"]) else
  if p = «king-david» then decide ((words.drop 24).take 1 = ["לדוד"]) else
  false

theorem textualCase  :
    (inPassage «jonathan1» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 29).take 8 = ["ואתה", "תמלוך", "על", "ישראל", "ואני", "אהיה", "לך", "למשנה"]) ∧
    (place «king-david» = 1 ∧ place «jonathan1» = place «king-david» + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (inPassage «jonathan1» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 20).take 5 = ["יונתן", "בן", "שאול", "דקא\"ל", "לדוד"]) ∧
    (place p = 2 ↔ p = «jonathan1») := by
  refine ⟨by decide, ?_⟩
  unfold place
  by_cases h : p = «king-david»
  · subst p; decide
  · simp [h]

end Talmud.JonathanSecondToDavid
