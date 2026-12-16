import VerifiedTalmud.Catalog
/-! 16b:16–18. The lower gap allows goats through and the upper gap isolates the top rope. The repeated placement question then turns to the middle. Illustrate the proposed inference in tenths of a handbreadth. A gap between three and four exceeds either three-unit side, but their sum exceeds it. This does not settle the later debate. -/
namespace Talmud.TheThreePositionsOfTheWideGap
open Catalog

def paragraph16 : List String := ["ותיסברא", "האי", "פחות", "מארבעה", "היכא", "מוקים", "ליה", "אי", "מוקים", "ליה", "תתאי", "הוה", "ליה", "כמחיצה", "שהגדיים", "בוקעין", "בה"]
def paragraph17 : List String := ["אי", "מוקים", "ליה", "עילאי", "אתי", "אוירא", "דהאי", "גיסא", "ודהאי", "גיסא", "ומבטל", "ליה"]
def paragraph18 : List String := ["אי", "מוקים", "ליה", "במיצעי", "הוה", "ליה", "עומד", "מרובה", "על", "הפרוץ", "משתי", "רוחות", "שמעת", "מינה", "עומד", "מרובה", "על", "הפרוץ", "משתי", "רוחות", "הוי", "עומד"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev combined145 (lower upper gap : Nat) := gap < lower + upper

theorem textualCase  :
    ((words.drop 7).take 4 = ["אי", "מוקים", "ליה", "תתאי"] ∧
     (words.drop 17).take 4 = ["אי", "מוקים", "ליה", "עילאי"] ∧
     (words.drop 29).take 4 = ["אי", "מוקים", "ליה", "במיצעי"]) ∧
    ((paragraph16.drop 7).take 4 = ["אי","מוקים","ליה","תתאי"] ∧ paragraph17.take 4 = ["אי","מוקים","ליה","עילאי"] ∧ paragraph18.take 4 = ["אי","מוקים","ליה","במיצעי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Nat) :
    ((words.drop 35).take 6 = ["עומד", "מרובה", "על", "הפרוץ", "משתי", "רוחות"] ∧
     (words.drop 41).take 10 = ["שמעת", "מינה", "עומד", "מרובה", "על", "הפרוץ", "משתי", "רוחות", "הוי", "עומד"]) ∧
    (30 < g → g < 40 → combined145 30 30 g ∧ ¬ combined145 30 0 g ∧ ¬ combined145 0 30 g) := by
  refine ⟨by decide, ?_⟩
  unfold combined145; omega

end Talmud.TheThreePositionsOfTheWideGap
