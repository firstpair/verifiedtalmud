import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 45b:17. He and one other interrupted their meal for Abba Mar to make a zimmun, although two need not interrupt. Positions: the number of diners who must interrupt, and whether the act was beyond the letter of the law. Rav Pappa acted beyond the letter of the law; by law two need not interrupt. -/
namespace Talmud.TwoInterruptForAbbaMar
open Catalog

def words : List String := ["ולא", "והא", "רב", "פפא", "אפסיק", "ליה", "לאבא", "מר", "בריה", "איהו", "וחד", "שאני", "רב", "פפא", "דלפנים", "משורת", "הדין", "הוא", "דעבד"]

abbrev interrupt (diners beyondLaw : Nat) : Bool := diners ≥ 3 || beyondLaw > 0

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abba-mar-b-rav-pappa» then decide ((words.drop 6).take 2 = ["לאבא", "מר"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abba-mar-b-rav-pappa» = true ∧
     (words.drop 2).take 9 = ["רב", "פפא", "אפסיק", "ליה", "לאבא", "מר", "בריה", "איהו", "וחד"]) ∧
    (interrupt 2 1 = true ∧ interrupt 3 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abba-mar-b-rav-pappa» = true ∧
     (words.drop 14).take 5 = ["דלפנים", "משורת", "הדין", "הוא", "דעבד"]) ∧
    (interrupt 2 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoInterruptForAbbaMar
