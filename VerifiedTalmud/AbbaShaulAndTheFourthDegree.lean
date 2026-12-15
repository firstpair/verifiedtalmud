import VerifiedTalmud.Catalog
/-! 29b:16–17. Rav Pappa objects that Rabbi Yosei may follow Abba Shaul, who says such a person renders two degrees impure and disqualifies one. The numbers are the impure and the disqualified steps. Had he followed Abba Shaul, he would have proved a fourth degree in sacred food from food touched by one who immersed that day, which already makes two impure steps. The number is the impure steps the source allows. -/
namespace Talmud.AbbaShaulAndTheFourthDegree
open Catalog

def paragraph16 : List String := ["מתקיף", "לה", "רב", "פפא", "ממאי", "דר'", "יוסי", "כרבנן", "סבירא", "ליה", "דילמא", "כאבא", "שאול", "ס\"ל", "דאמר", "לטמא", "שנים", "ולפסול", "אחד"]
def paragraph17 : List String := ["אי", "סלקא", "דעתך", "כאבא", "שאול", "ס\"ל", "לייתיה", "לרביעי", "בקודש", "מאוכל", "שבא", "מחמת", "טבול", "יום"]

def words : List String := paragraph16 ++ paragraph17
abbrev abbaShaulSteps (impure unfit : Nat) : Nat := impure + unfit
abbrev reachesFourth (impureSteps : Nat) : Bool := impureSteps ≥ 2

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abba-shaul» then decide ((words.drop 11).take 2 = ["כאבא", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 14).take 5 = ["דאמר", "לטמא", "שנים", "ולפסול", "אחד"]) ∧
    (abbaShaulSteps 2 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 25).take 8 = ["לייתיה", "לרביעי", "בקודש", "מאוכל", "שבא", "מחמת", "טבול", "יום"]) ∧
    (reachesFourth 2 = true ∧ reachesFourth 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbaShaulAndTheFourthDegree
