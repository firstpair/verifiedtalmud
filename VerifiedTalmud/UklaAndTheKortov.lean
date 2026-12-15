import VerifiedTalmud.Catalog
/-! 90a:1. The mishna lists a hin, a half-hin, a third of a hin and a quarter of a hin. A hin is twelve log (stated in the English, not in this Hebrew line), so the measures are twelve, six, four and three log. The smallest measure is one-eighth of an eighth of a log, called a kortov; a log holds sixty-four of them. -/
namespace Talmud.UklaAndTheKortov
open Catalog

def words : List String := ["ועוכלא", "וכמה", "היא", "עוכלא", "אחד", "מחמשה", "ברביע", "ובמדת", "הלח", "הוא", "עושה", "הין", "וחצי", "הין", "ושלישית", "ההין", "ורביעית", "ההין", "ולוג", "וחצי", "לוג", "ורביעית", "ושמינית", "ואחד", "משמונה", "בשמינית", "וזהו", "קורטוב"]

abbrev hinParts (hin : Nat) : List Nat := [hin, hin / 2, hin / 3, hin / 4]
abbrev kortovsInLog (eighths : Nat) : Nat := eighths * eighths

theorem textualCase  :
    ((words.drop 11).take 7 = ["הין", "וחצי", "הין", "ושלישית", "ההין", "ורביעית", "ההין"]) ∧
    (hinParts 12 = [12, 6, 4, 3]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 5 = ["ואחד", "משמונה", "בשמינית", "וזהו", "קורטוב"]) ∧
    (kortovsInLog 8 = 64 ∧ kortovsInLog 4 = 16) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UklaAndTheKortov
