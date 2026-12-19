import VerifiedTalmud.Catalog
/-! 33a:6–7. Hold the claim for wages fixed. Model the two obvious cases by availability in town or only at home. An ambiguous answer matters in the intermediate case. Under the proposed explanation of the baraita, take entry permission as decisive for these injuries. The reported exemption then identifies the instruction to wait. -/
namespace Talmud.WhatYesAtTheDoorAuthorizes
open Catalog

def paragraph6 : List String := ["לא", "צריכא", "בגברא", "דשכיח", "ולא", "שכיח", "וקרי", "אבבא", "ואמר", "להו", "אין", "מר", "סבר", "אין", "עול", "תא", "משמע", "ומ\"ס", "אין", "קום", "אדוכתך", "משמע"]
def paragraph7 : List String := ["תניא", "כמ\"ד", "אין", "קום", "אדוכתך", "משמע", "דתניא", "פועל", "שנכנס", "לתבוע", "שכרו", "מבעה\"ב", "ונגחו", "שורו", "של", "בעה\"ב", "או", "נשכו", "כלבו", "פטור", "אע\"פ", "שנכנס", "ברשות", "אמאי", "פטור", "אלא", "לאו", "דקרי", "אבבא", "ואמר", "ליה", "אין", "וש\"מ", "אין", "קום", "אדוכתך", "משמע:"]

def words : List String := paragraph6 ++ paragraph7
def context33ap5 : List String := ["ה\"ד", "אי", "דשכיח", "במתא", "מ\"ט", "דאחרים", "אי", "דשכיח", "בבית", "מ\"ט", "דת\"ק"]
inductive WhereFound where
  | town | sometimes | home
  deriving DecidableEq
def invited (enter : Bool) : WhereFound → Bool
  | .town => false
  | .home => true
  | .sometimes => enter
def exempt (enter : Bool) (place : WhereFound) := !invited enter place

theorem textualCase (w : WhereFound) :
    ((words.drop 2).take 4 = ["בגברא", "דשכיח", "ולא", "שכיח"] ∧
     (words.drop 13).take 9 = ["אין", "עול", "תא", "משמע", "ומ\"ס", "אין", "קום", "אדוכתך", "משמע"]) ∧
    (((context33ap5.drop 1).take 3 = ["אי", "דשכיח", "במתא"] ∧ (context33ap5.drop 6).take 3 = ["אי", "דשכיח", "בבית"]) ∧ (invited true w ≠ invited false w ↔ w = .sometimes)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (enter : Bool) :
    ((words.drop 29).take 4 = ["פועל", "שנכנס", "לתבוע", "שכרו"] ∧
     (words.drop 34).take 8 = ["ונגחו", "שורו", "של", "בעה\"ב", "או", "נשכו", "כלבו", "פטור"] ∧
     (words.drop 49).take 10 = ["דקרי", "אבבא", "ואמר", "ליה", "אין", "וש\"מ", "אין", "קום", "אדוכתך", "משמע:"]) ∧
    (exempt enter .sometimes = true ↔ enter = false) := by
  refine ⟨by decide, ?_⟩
  cases enter <;> decide

end Talmud.WhatYesAtTheDoorAuthorizes
