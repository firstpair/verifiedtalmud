import VerifiedTalmud.Catalog
/-! 29a:9–10. Client means the Israelite is receiving the haircut. The forelock instruction addresses the reverse assignment. Track the rationale offered in the passage for the private setting. -/
namespace Talmud.TwoDirectionsOfTheHaircut
open Catalog

def paragraph9 : List String := ["ואין", "מסתפרין", "מהן", "בכל", "מקום:", "ת\"ר", "ישראל", "המסתפר", "מעובד", "כוכבים", "רואה", "במראה", "ועובד", "כוכבים", "המסתפר", "מישראל", "כיון", "שהגיע", "לבלוריתו", "שומט", "את", "ידו"]
def paragraph10 : List String := ["אמר", "מר", "ישראל", "המסתפר", "מעובד", "כוכבים", "רואה", "במראה", "היכי", "דמי", "אי", "ברשות", "הרבים", "ל\"ל", "מראה", "ואי", "ברשות", "היחיד", "כי", "רואה", "מאי", "הוי", "לעולם", "ברה\"י", "וכיון", "דאיכא", "מראה", "מתחזי", "כאדם", "חשוב"]

def words : List String := paragraph9 ++ paragraph10
abbrev mirror (client privatePlace : Bool) := client && privatePlace
abbrev withdraw (client forelock : Bool) := !client && forelock

theorem textualCase (c p f : Bool) :
    ((words.drop 6).take 6 = ["ישראל", "המסתפר", "מעובד", "כוכבים", "רואה", "במראה"] ∧
     (words.drop 12).take 10 = ["ועובד", "כוכבים", "המסתפר", "מישראל", "כיון", "שהגיע", "לבלוריתו", "שומט", "את", "ידו"]) ∧
    (¬ (mirror c p = true ∧ withdraw c f = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> cases f <;> decide

theorem consequence (c : Bool) :
    ((words.drop 32).take 5 = ["אי", "ברשות", "הרבים", "ל\"ל", "מראה"] ∧
     (words.drop 44).take 8 = ["לעולם", "ברה\"י", "וכיון", "דאיכא", "מראה", "מתחזי", "כאדם", "חשוב"]) ∧
    (mirror c true ≠ mirror c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoDirectionsOfTheHaircut
