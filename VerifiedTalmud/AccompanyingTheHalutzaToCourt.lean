import VerifiedTalmud.Catalog
/-! 41a:1. Starting with the relative who accompanies the halutza, the pair records presence in court and the decree concerning that relative’s co-wife. The co-wife does not accompany the halutza. Her relative therefore falls outside this decree against mistaken identification. -/
namespace Talmud.AccompanyingTheHalutzaToCourt
open Catalog

def words : List String := ["הך", "דאזלא", "בהדה", "לבי", "דינא", "גזרו", "בהו", "רבנן", "האי", "דלא", "אזלא", "בהדה", "לבי", "דינא", "לא", "גזרו", "בהו", "רבנן:"]

abbrev decree117 (relativeFirst : Bool) := if relativeFirst then (true,true) else (false,false)

theorem textualCase  :
    ((words.drop 0).take 8 = ["הך", "דאזלא", "בהדה", "לבי", "דינא", "גזרו", "בהו", "רבנן"]) ∧
    (decree117 true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 8).take 10 = ["האי", "דלא", "אזלא", "בהדה", "לבי", "דינא", "לא", "גזרו", "בהו", "רבנן:"]) ∧
    ((decree117 (!r)).2 = (!(decree117 r).1)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AccompanyingTheHalutzaToCourt
