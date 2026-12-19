import VerifiedTalmud.Catalog
/-! 3a:1–2. Invalid. Designated for that divorce. -/
namespace Talmud.SameNameDivorce
open Catalog

def paragraph1 : List String := ["יתר", "על", "כן", "כתב", "לגרש", "את", "אשתו", "ונמלך", "מצאו", "בן", "עירו", "ואמר", "לו", "שמי", "כשמך", "ושם", "אשתי", "כשם", "אשתך", "פסול", "לגרש", "בו"]
def paragraph2 : List String := ["דילמא", "שאני", "התם", "דאינתיק", "ליה", "לשם", "גירושין", "דההוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid4310 : Bool := false

theorem textualCase  :
    ((words.drop 13).take 9 = ["שמי", "כשמך", "ושם", "אשתי", "כשם", "אשתך", "פסול", "לגרש", "בו"]) ∧
    (valid4310 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 5 = ["דאינתיק", "ליה", "לשם", "גירושין", "דההוא"]) ∧
    (valid4310 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SameNameDivorce
