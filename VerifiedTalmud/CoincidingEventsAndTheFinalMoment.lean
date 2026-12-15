import VerifiedTalmud.Catalog
/-! 40b:1–4. Represent Pappa’s simultaneity proposal by equal times. Ulla’s minimal-act criterion takes the first qualifying moment. Compare the proposed declaration with the earlier rule for any pair of distinct ordered moments. -/
namespace Talmud.CoincidingEventsAndTheFinalMoment
open Catalog

def paragraph1 : List String := ["מחתך", "בעפר", "הוא", "אמר", "רב", "פפא", "הכא", "בחטאת", "העוף", "עסקינן", "דכולהו", "בהדי", "הדדי", "קאתי"]
def paragraph2 : List String := ["מכדי", "רב", "הונא", "כמאן", "אמרה", "לשמעתיה", "כעולא", "ועולא", "מעשה", "כל", "דהו", "קאמר"]
def paragraph3 : List String := ["אלא", "באומר", "בגמר", "זביחה", "הוא", "עובדה"]
def paragraph4 : List String := ["אי", "הכי", "מאי", "איריא", "חטאת", "לישמעינן", "זבח"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev onset (onlyAtEnd : Bool) (first last : Nat) := if onlyAtEnd then last else first

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna» then decide ((words.drop 15).take 2 = ["רב", "הונא"]) else
  if p = «ulla» then decide ((words.drop 20).take 1 = ["כעולא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 3).take 11 = ["אמר", "רב", "פפא", "הכא", "בחטאת", "העוף", "עסקינן", "דכולהו", "בהדי", "הדדי", "קאתי"] ∧
     (words.drop 20).take 6 = ["כעולא", "ועולא", "מעשה", "כל", "דהו", "קאמר"]) ∧
    (onset false a b = b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (a b : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 26).take 6 = ["אלא", "באומר", "בגמר", "זביחה", "הוא", "עובדה"] ∧
     (words.drop 32).take 7 = ["אי", "הכי", "מאי", "איריא", "חטאת", "לישמעינן", "זבח"]) ∧
    (a < b → onset false a b < onset true a b ∧ onset true a b = b) := by
  refine ⟨by decide, ?_⟩
  simp [onset]

end Talmud.CoincidingEventsAndTheFinalMoment
