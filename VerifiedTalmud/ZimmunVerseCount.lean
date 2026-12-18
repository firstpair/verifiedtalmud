import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 45a:6. One speaker addresses others in the plural, so at least two besides himself. The first verse likewise has one speaker calling on others in the plural. -/
namespace Talmud.ZimmunVerseCount
open Catalog

def words : List String := ["גמ׳", "מה\"מ", "אמר", "רב", "אסי", "דאמר", "קרא", "(תהלים", "לד,", "ד)", "גדלו", "לה'", "אתי", "ונרוממה", "שמו", "יחדו", "רבי", "אבהו", "אמר", "מהכא", "(דברים", "לב,", "ג)", "כי", "שם", "ה'", "אקרא", "הבו", "גודל", "לאלהינו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 17).take 1 = ["אבהו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 3).take 2 = ["רב", "אסי"]) else
  false

theorem textualCase (others : Nat) :
    (participant «rav-assi» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     (words.drop 23).take 7 = ["כי", "שם", "ה'", "אקרא", "הבו", "גודל", "לאלהינו"]) ∧
    (2 ≤ others → 3 ≤ others + 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (others : Nat) :
    (participant «rav-assi» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     (words.drop 13).take 3 = ["ונרוממה", "שמו", "יחדו"]) ∧
    (2 ≤ others → 3 ≤ 1 + others)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ZimmunVerseCount
