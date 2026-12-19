import VerifiedTalmud.Catalog
/-! 10b:1. Forbidden. Joy. -/
namespace Talmud.FestivalNotMuktzeBirds
open Catalog

def words : List String := ["אבל", "ביום", "טוב", "אסור", "דזימנין", "דמשתכחי", "שמנים", "כחושים", "וכחושים", "שמנים", "וקמטלטל", "מידי", "דלא", "חזי", "ליה", "אי", "נמי", "זימנין", "דמשתכחי", "כלהו", "כחושים", "ושביק", "להו", "ואתי", "לאמנועי", "משמחת", "יום", "טוב:"]

abbrev permitted5661 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["אבל", "ביום", "טוב", "אסור"]) ∧
    (permitted5661 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 5 = ["ואתי", "לאמנועי", "משמחת", "יום", "טוב:"]) ∧
    (permitted5661 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FestivalNotMuktzeBirds
