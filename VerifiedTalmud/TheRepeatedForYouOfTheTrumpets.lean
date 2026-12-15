import VerifiedTalmud.Catalog
/-! 28b:1–3. Count only the cited instructions, excluding the surrounding discussion of the same word. Test the local proposal that repetition supports a generational restriction. One occurrence may already serve another interpretive purpose. -/
namespace Talmud.TheRepeatedForYouOfTheTrumpets
open Catalog

def paragraph1 : List String := ["שעשה", "משה", "כשרים", "לו", "וכשרים", "לדורות", "חצוצרות", "כשרות", "לו", "ופסולות", "לדורות"]
def paragraph2 : List String := ["חצוצרות", "מ\"ט", "אילימא", "דאמר", "קרא", "(במדבר", "י,", "ב)", "עשה", "לך", "לך", "ולא", "לדורות", "אלא", "מעתה", "(דברים", "י,", "א)", "ועשית", "לך", "ארון", "עץ", "הכי", "נמי", "דלך", "ולא", "לדורות"]
def paragraph3 : List String := ["אלא", "אי", "למאן", "דאמר", "לך", "משלך", "אי", "למ\"ד", "כביכול", "בשלך", "אני", "רוצה", "יותר", "משלהם", "האי", "נמי", "מיבעי", "ליה", "להכי", "שאני", "התם", "דאמר", "קרא", "לך", "לך", "תרי", "זימני", "עשה", "לך", "והיו", "לך"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev occurrences (xs : List String) := xs.count "לך"
abbrev restricted (threshold : Nat) (xs : List String) := threshold ≤ occurrences xs

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 1).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 29).take 4 = ["ועשית", "לך", "ארון", "עץ"] ∧
     (words.drop 65).take 4 = ["עשה", "לך", "והיו", "לך"]) ∧
    (occurrences (paragraph2.drop 18 |>.take 4) = 1 ∧ occurrences (paragraph3.reverse.take 4) = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 7).take 4 = ["כשרות", "לו", "ופסולות", "לדורות"] ∧
     (words.drop 61).take 4 = ["לך", "לך", "תרי", "זימני"]) ∧
    ((restricted n ["לך","לך"] ∧ ¬ restricted n ["לך"]) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  simp [restricted, occurrences]; omega

end Talmud.TheRepeatedForYouOfTheTrumpets
