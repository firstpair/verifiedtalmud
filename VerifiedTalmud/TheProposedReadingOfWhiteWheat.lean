import VerifiedTalmud.Catalog
/-! 14a:12. Given a named commodity, the first interpretation turns on whether an idolatrous purpose is expressly stated. The suggestion permits the request naming only the grain and excludes the explicit purpose. The Gemara is testing that suggestion. -/
namespace Talmud.TheProposedReadingOfWhiteWheat
open Catalog

def words : List String := ["תנן", "ושאר", "כל", "הדברים", "סתמן", "מותר", "ופירושן", "אסור", "מאי", "סתמן", "ומאי", "פירושן", "אילימא", "סתמא", "דקאמר", "חיטי", "חוורתא", "פירושן", "דקאמר", "לעבודת", "כוכבים"]

abbrev sale518 (namedCommodity statedPurpose : Bool) := namedCommodity && !statedPurpose

theorem textualCase (p : Bool) :
    ((words.drop 1).take 7 = ["ושאר", "כל", "הדברים", "סתמן", "מותר", "ופירושן", "אסור"]) ∧
    (sale518 true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 12).take 9 = ["אילימא", "סתמא", "דקאמר", "חיטי", "חוורתא", "פירושן", "דקאמר", "לעבודת", "כוכבים"]) ∧
    (sale518 true false = true ∧ sale518 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheProposedReadingOfWhiteWheat
