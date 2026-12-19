import VerifiedTalmud.Catalog
/-! 34a:1. None. Struck until he focuses. -/
namespace Talmud.NoFamiliarityWithHeaven
open Catalog

def words : List String := ["חברותא", "כלפי", "שמיא", "מי", "איכא", "אי", "לא", "כוון", "דעתיה", "מעיקרא", "מחינן", "ליה", "במרזפתא", "דנפחא", "עד", "דמכוין", "דעתיה:"]

abbrev familiar3780 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["חברותא", "כלפי", "שמיא", "מי", "איכא"]) ∧
    (familiar3780 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["מחינן", "ליה", "במרזפתא", "דנפחא", "עד", "דמכוין", "דעתיה:"]) ∧
    (familiar3780 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFamiliarityWithHeaven
