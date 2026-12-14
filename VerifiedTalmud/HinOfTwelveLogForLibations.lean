import VerifiedTalmud.Catalog
/-! 89a:15–16. Half a hin for a bull, a third for a ram and a quarter for a lamb (Numbers 28:14); with a hin of twelve log these are six, four and three. The paragraph names no one. “This shall be (זה) a holy anointing oil to Me” (Exodus 30:31): the letters of זה, zayin 7 and he 5, add up to twelve, the log in a hin. -/
namespace Talmud.HinOfTwelveLogForLibations
open Catalog

def paragraph15 : List String := ["ששה", "לפר", "ארבעה", "לאיל", "שלשה", "לכבש:", "מנלן", "דכתיב", "(במדבר", "כח,", "יד)", "ונסכיהם", "חצי", "ההין", "יהיה", "לפר"]
def paragraph16 : List String := ["הין", "תריסר", "לוגי", "הויין", "דכתיב", "(שמות", "ל,", "כד)", "שמן", "זית", "הין", "וכתיב", "(שמות", "ל,", "לא)", "שמן", "משחת", "קדש", "יהיה", "זה", "לי", "לדורותיכם", "זה", "בגימטריא", "תריסר", "הויין:"]

def words : List String := paragraph15 ++ paragraph16
abbrev hin : Nat := 12
abbrev zayin : Nat := 7
abbrev heLetter : Nat := 5

theorem textualCase  :
    ((words.drop 0).take 5 = ["ששה", "לפר", "ארבעה", "לאיל", "שלשה"]) ∧
    (hin / 2 = 6 ∧ hin / 3 = 4 ∧ hin / 4 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 3 = ["זה", "בגימטריא", "תריסר"]) ∧
    (zayin + heLetter = hin) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HinOfTwelveLogForLibations
