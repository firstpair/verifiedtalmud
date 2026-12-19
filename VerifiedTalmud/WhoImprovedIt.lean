import VerifiedTalmud.Catalog
/-! 110a:13. We improved it. Asked. -/
namespace Talmud.WhoImprovedIt
open Catalog

def words : List String := ["יתומים", "אומרים", "אנו", "השבחנו", "ובעל", "חוב", "אומר", "אביכם", "השביח", "על", "מי", "להביא", "ראיה"]

abbrev disputed3838 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["יתומים", "אומרים", "אנו", "השבחנו"]) ∧
    (disputed3838 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["על", "מי", "להביא", "ראיה"]) ∧
    (disputed3838 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoImprovedIt
