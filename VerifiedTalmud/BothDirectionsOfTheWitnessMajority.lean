import VerifiedTalmud.Catalog
/-! 32a:3. Restrict to the stated class of otherwise disqualified witnesses with a clear majority. Both rules follow the majority when it requires drinking. Following a majority that excuses drinking separates the accepted reading from the proposed restriction. -/
namespace Talmud.BothDirectionsOfTheWitnessMajority
open Catalog

def words : List String := ["ותרתי", "בפסולי", "עדות", "למה", "לי", "מהו", "דתימא", "כי", "אזלינן", "בתר", "רוב", "דיעות", "לחומרא", "אבל", "לקולא", "לא", "אזלינן", "קמ\"ל"]

abbrev followMajority (restricted stringent : Bool) := !restricted || stringent

theorem textualCase (r : Bool) :
    ((words.drop 7).take 6 = ["כי", "אזלינן", "בתר", "רוב", "דיעות", "לחומרא"]) ∧
    (followMajority r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    ((words.drop 13).take 5 = ["אבל", "לקולא", "לא", "אזלינן", "קמ\"ל"]) ∧
    ((followMajority true s ≠ followMajority false s) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BothDirectionsOfTheWitnessMajority
