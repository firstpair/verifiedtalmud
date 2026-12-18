import VerifiedTalmud.Catalog
/-! 31a:1. The flag says whether it became a tereifa before conceiving. It became a tereifa and then conceived. -/
namespace Talmud.TereifaThenConceived
open Catalog

def words : List String := ["ולד", "טרפה", "כו'", "למ\"ד", "טרפה", "(אינה)", "ילדה", "משכחת", "לה", "כגון", "שנטרפה", "ולבסוף", "עיברה"]

abbrev found2860 (tereifaFirst : Bool) : Bool := tereifaFirst

theorem textualCase  :
    ((words.drop 3).take 4 = ["למ\"ד", "טרפה", "(אינה)", "ילדה"]) ∧
    (found2860 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["משכחת", "לה", "כגון", "שנטרפה", "ולבסוף", "עיברה"]) ∧
    (found2860 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TereifaThenConceived
