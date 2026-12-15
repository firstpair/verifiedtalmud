import VerifiedTalmud.Catalog
/-! 5b:2–4. The flag marks blood an unfit priest collected first. That renders the rest leftovers. Rav Asi, whose question precedes this, is not named, because two catalog entries share the Hebrew רב אסי. The flag marks blood an unfit priest collected first. With an unfit collection first, the fit priest’s sprinkling counts for nothing; without it, it counts. -/
namespace Talmud.UnfitCollectorMakesLeftovers
open Catalog

def paragraph2 : List String := ["אלא", "לעולם", "דמעילה", "דוקא"]
def paragraph3 : List String := ["והא", "קמ\"ל", "דפסול", "עושה", "שיריים"]
def paragraph4 : List String := ["אע\"ג", "דקיבל", "פסול", "וזרק", "וקיבל", "כשר", "וזרק", "לאו", "כלום", "היא", "מאי", "טעמא", "דשיריים", "נינהו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev sprinklingCounts (leftovers : Bool) : Bool := !leftovers
abbrev leftoversAfter (unfitCollected : Bool) : Bool := unfitCollected

theorem textualCase  :
    ((words.drop 6).take 3 = ["דפסול", "עושה", "שיריים"]) ∧
    (sprinklingCounts (leftoversAfter true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    ((words.drop 12).take 7 = ["וזרק", "וקיבל", "כשר", "וזרק", "לאו", "כלום", "היא"]) ∧
    (sprinklingCounts (leftoversAfter u) = !u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UnfitCollectorMakesLeftovers
