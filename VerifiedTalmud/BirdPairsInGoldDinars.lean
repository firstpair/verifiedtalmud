import VerifiedTalmud.Catalog
/-! 166a:6–7. Five births and five discharges. For certain births the baraita leaves the rest obligatory. His teaching, given when pairs of birds cost gold dinars, removed that duty. He is taken as the first of that name, in Jerusalem before the destruction. -/
namespace Talmud.BirdPairsInGoldDinars
open Catalog

def paragraph6 : List String := ["דתניא", "האשה", "שהיו", "עליה", "ספק", "חמש", "לידות", "ספק", "חמש", "זיבות", "מביאה", "קרבן", "אחד", "ואוכלת", "בזבחים", "ואין", "השאר", "עליה", "חובה", "היו", "עליה", "חמש", "לידות", "ודאות", "חמש", "זיבות", "ודאות", "מביאה", "קרבן", "אחד", "ואוכלת", "בזבחים", "והשאר", "עליה", "חובה"]
def paragraph7 : List String := ["מעשה", "ועמדו", "קינים", "בירושלים", "בדינרי", "זהב", "אמר", "רבן", "שמעון", "בן", "גמליאל", "המעון", "הזה", "אם", "אלין", "הלילה", "עד", "שיהו", "בדינרין", "נכנס", "לבית", "דין", "ולימד", "האשה", "שהיו", "עליה", "חמש", "לידות", "ודאות", "חמש", "זיבות", "ודאות", "מביאה", "קרבן", "אחד", "ואוכלת", "בזבחים", "ואין", "השאר", "עליה", "חובה"]

def words : List String := paragraph6 ++ paragraph7
abbrev restOwed (taughtInCourt : Bool) := !taughtInCourt

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel» then decide ((words.drop 43).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (b z : Nat) :
    (inPassage «rabban-shimon-b-gamliel» = true ∧
     (words.drop 1).take 12 = ["האשה", "שהיו", "עליה", "ספק", "חמש", "לידות", "ספק", "חמש", "זיבות", "מביאה", "קרבן", "אחד"]) ∧
    (b = 5 → z = 5 → b + z = 10 ∧ 1 < b + z) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «rabban-shimon-b-gamliel» = true ∧
     (words.drop 15).take 4 = ["ואין", "השאר", "עליה", "חובה"]) ∧
    (restOwed t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BirdPairsInGoldDinars
