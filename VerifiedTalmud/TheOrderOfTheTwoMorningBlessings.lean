import VerifiedTalmud.Catalog
/-! 12a:1–3. Assume the love blessing was recited first. If the light blessing follows at its time, the completed sequence fits both the order-only and the single-blessing interpretations. The counterreading requires both blessings in either order. The alternative allows one alone. Exactly one missing blessing separates them. -/
namespace Talmud.TheOrderOfTheTwoMorningBlessings
open Catalog

def paragraph1 : List String := ["אלא", "אי", "אמרת", "אהבה", "רבה", "הוו", "אמרי", "מאי", "ברכות", "אין", "מעכבות", "זו", "את", "זו", "דלמא", "האי", "דלא", "אמרי", "יוצר", "אור", "משום", "דלא", "מטא", "זמן", "יוצר", "אור", "וכי", "מטא", "זמן", "יוצר", "אור", "הוו", "אמרי"]
def paragraph2 : List String := ["ואי", "מכללא", "מאי"]
def paragraph3 : List String := ["דאי", "מכללא", "לעולם", "אהבה", "רבה", "הוו", "אמרי", "וכי", "מטא", "זמן", "יוצר", "אור", "הוו", "אמרי", "ליה", "ומאי", "ברכות", "אין", "מעכבות", "זו", "את", "זו", "סדר", "ברכות:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev orderFree1456 (love light : Bool) := love && light
abbrev oneEnough1456 (love light : Bool) := love || light

theorem textualCase (later : Bool) :
    ((words.drop 21).take 12 = ["דלא", "מטא", "זמן", "יוצר", "אור", "וכי", "מטא", "זמן", "יוצר", "אור", "הוו", "אמרי"] ∧
     (words.drop 33).take 3 = ["ואי", "מכללא", "מאי"]) ∧
    (orderFree1456 true later = oneEnough1456 true later ↔ later = true) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 43).take 8 = ["וכי", "מטא", "זמן", "יוצר", "אור", "הוו", "אמרי", "ליה"] ∧
     (words.drop 51).take 9 = ["ומאי", "ברכות", "אין", "מעכבות", "זו", "את", "זו", "סדר", "ברכות:"]) ∧
    (orderFree1456 a b ≠ oneEnough1456 a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheOrderOfTheTwoMorningBlessings
