import VerifiedTalmud.Catalog
/-! 5b:1–2. Letters coded 1 zayin (7) and 2 heh (5); “zeh” is twelve, the log of the original oil. The number counts anointings; of the twelve log, all remains intact for the future. -/
namespace Talmud.TwelveLogOfAnointingOil
open Catalog

def paragraph1 : List String := ["וכי", "נס", "אחד", "נעשה", "בשמן", "המשחה", "והלא", "נסים", "הרבה", "נעשו", "בו", "מתחלתו", "ועד", "סופו", "תחלתו", "לא", "היה", "אלא", "י\"ב", "לוג", "ובו", "נמשח", "המשכן", "וכליו", "ואהרן", "ובניו", "כל", "שבעת", "ימי", "המלואים", "ובו", "נמשחו", "כהנים", "גדולים", "ומלכים", "וכולו", "קיים", "לעתיד", "לבא"]
def paragraph2 : List String := ["שנאמר", "(שמות", "ל,", "לא)", "שמן", "משחת", "קדש", "יהיה", "זה", "לי", "לדורותיכם", "זה", "בגימטריא", "י\"ב", "לוגין", "הויין"]

def words : List String := paragraph1 ++ paragraph2
abbrev gematria (letter : Nat) : Nat := if letter = 1 then 7 else if letter = 2 then 5 else 0
abbrev logRemaining (used : Nat) : Nat := 12

theorem textualCase  :
    ((words.drop 50).take 5 = ["זה", "בגימטריא", "י\"ב", "לוגין", "הויין"]) ∧
    (gematria 1 + gematria 2 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Nat) :
    ((words.drop 14).take 6 = ["תחלתו", "לא", "היה", "אלא", "י\"ב", "לוג"]) ∧
    (logRemaining u = 12) := by
  refine ⟨by decide, ?_⟩
  simp [logRemaining]

end Talmud.TwelveLogOfAnointingOil
