import VerifiedTalmud.Catalog
/-! 72b:14. The first tanna rules it is not a valid bill and Rabbi Yosei says such a bill is valid; the first flag selects Rabbi Yosei’s view, the others mark writing within the twelve months and giving after them. The Mishnah’s Rabbi Yosei, taken as the Tanna Rabbi Yose ben Ḥalafta, is the one who calls it a valid bill; anyone the model marks as validating it is he. -/
namespace Talmud.BillWrittenWithinGivenAfterTwelveMonths
open Catalog

def words : List String := ["רבי", "יוסי", "מאי", "היא", "דתנן", "כתבו", "ותנו", "גט", "לאשתי", "אם", "לא", "באתי", "מיכן", "ועד", "י\"ב", "חדש", "כתבוהו", "בתוך", "י\"ב", "חדש", "ונתנו", "לאחר", "י\"ב", "חדש", "אינו", "גט", "ר'", "יוסי", "אומר", "כזה", "גט:"]

abbrev valid (yoseView writtenWithin givenAfter : Bool) : Bool := if writtenWithin && givenAfter then yoseView else true
abbrev validates (p : Person) : Bool := decide (p = «rabbi-yose-b-chalafta»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (y w : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 3 = ["אומר", "כזה", "גט:"]) ∧
    (valid false true true = false ∧ valid true true true = true ∧ valid y w false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["רבי", "יוסי", "מאי", "היא", "דתנן"]) ∧
    (∀ p : Person, validates p = true → p = «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.BillWrittenWithinGivenAfterTwelveMonths
