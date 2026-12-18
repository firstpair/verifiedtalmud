import VerifiedTalmud.Catalog
/-! 13a:1. Jedaiah stays. Jedaiah. -/
namespace Talmud.JedaiahPrimaryJehoiaribSecondary
open Catalog

def words : List String := ["בא", "חרים", "ונטל", "חלקו", "וחלק", "חביריו", "שש", "וכן", "פשחור", "וכן", "אימר", "התקינו", "נביאים", "שביניהם", "שאפי'", "יהויריב", "ראש", "משמרות", "עולה", "לא", "ידחה", "ידעיה", "ממקומו", "אלא", "ידעיה", "עיקר", "ויהויריב", "טפל", "לו", "אלא", "אשארא:"]

abbrev primary3219 : String := "Jedaiah"

theorem textualCase  :
    ((words.drop 14).take 9 = ["שאפי'", "יהויריב", "ראש", "משמרות", "עולה", "לא", "ידחה", "ידעיה", "ממקומו"]) ∧
    (primary3219 = "Jedaiah") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["אלא", "ידעיה", "עיקר", "ויהויריב", "טפל", "לו"]) ∧
    (primary3219 = "Jedaiah") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JedaiahPrimaryJehoiaribSecondary
