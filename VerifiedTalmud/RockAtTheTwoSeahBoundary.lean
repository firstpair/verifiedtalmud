import VerifiedTalmud.Catalog
/-! 67b:13–14. One may carry throughout the rock, but neither to nor from the sea. The model uses whole units of area. On a larger rock the two permissions reverse. The contrast concerns this decree and does not redefine Torah domains. -/
namespace Talmud.RockAtTheTwoSeahBoundary
open Catalog

def paragraph13 : List String := ["בית", "סאתים", "דשרי", "לטלטולי", "בכוליה", "אסרי", "רבנן", "לטלטולי", "לא", "מן", "הים", "לתוכו", "ולא", "מתוכו", "לים", "מ\"ט", "רה\"י", "גמורה", "היא"]
def paragraph14 : List String := ["יתר", "מבית", "סאתים", "דאסור", "לטלטולי", "בכוליה", "שרו", "רבנן", "לטלטולי", "מתוכו", "לים", "ומן", "הים", "לתוכו", "מ\"ט", "דלמא", "אמרי", "רה\"י", "גמורה", "היא", "ואתי", "לטלטולי", "בכוליה"]

def words : List String := paragraph13 ++ paragraph14
abbrev acrossRock (area : Nat) := decide (area ≤ 2)
abbrev toOrFromSea (area : Nat) := decide (2 < area)

theorem textualCase  :
    ((words.drop 0).take 5 = ["בית", "סאתים", "דשרי", "לטלטולי", "בכוליה"] ∧
     (words.drop 8).take 7 = ["לא", "מן", "הים", "לתוכו", "ולא", "מתוכו", "לים"]) ∧
    (acrossRock 2 = true ∧ toOrFromSea 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Nat) :
    ((words.drop 19).take 3 = ["יתר", "מבית", "סאתים"] ∧
     (words.drop 25).take 8 = ["שרו", "רבנן", "לטלטולי", "מתוכו", "לים", "ומן", "הים", "לתוכו"]) ∧
    (2 < a → acrossRock a = false ∧ toOrFromSea a = true) := by
  refine ⟨by decide, ?_⟩
  simp [acrossRock,toOrFromSea]

end Talmud.RockAtTheTwoSeahBoundary
