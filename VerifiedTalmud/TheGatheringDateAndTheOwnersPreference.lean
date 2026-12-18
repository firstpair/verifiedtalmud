import VerifiedTalmud.Catalog
/-! 58a:2–3. Treat a preference to perform the mitzva first as a voluntary reason to wait. Assume no other impediment. The threshing-floor analogy marks the point at which the outstanding animal tithe becomes a restriction. -/
namespace Talmud.TheGatheringDateAndTheOwnersPreference
open Catalog

def paragraph2 : List String := ["ואע\"ג", "דתנן", "עד", "שלא", "הגיע", "הגורן", "מותר", "למכור", "ולשחוט", "ניחא", "ליה", "דליתעביד", "מצוה", "בממוניה", "והדר", "לזבון", "וליכול"]
def paragraph3 : List String := ["ואמאי", "קרי", "ליה", "גורן", "דטבלה", "כגורן"]

def words : List String := paragraph2 ++ paragraph3
abbrev allowed1559 (date tithed : Bool) := !date || tithed
abbrev proceed1559 (date tithed prefers : Bool) := allowed1559 date tithed && (tithed || !prefers)

theorem textualCase (t p : Bool) :
    ((words.drop 2).take 7 = ["עד", "שלא", "הגיע", "הגורן", "מותר", "למכור", "ולשחוט"] ∧
     (words.drop 9).take 8 = ["ניחא", "ליה", "דליתעביד", "מצוה", "בממוניה", "והדר", "לזבון", "וליכול"]) ∧
    (allowed1559 false t ≠ proceed1559 false t p ↔ t = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

theorem consequence (t : Bool) :
    ((words.drop 6).take 3 = ["מותר", "למכור", "ולשחוט"] ∧
     (words.drop 17).take 6 = ["ואמאי", "קרי", "ליה", "גורן", "דטבלה", "כגורן"]) ∧
    (allowed1559 false t ≠ allowed1559 true t ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheGatheringDateAndTheOwnersPreference
