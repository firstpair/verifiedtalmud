import VerifiedTalmud.Catalog
/-! 5b:23–25. A distinction blocks an inference when both retained sources have the feature and the missing species lacks it. Use Paschal eligibility and the communal idolatry offerings. The last feature is the extra altar requirement shared by cattle and sheep. Check uniqueness among the three proposed differences, without presuming they exhaust every possible argument. -/
namespace Talmud.WhyEachOfThreeSpeciesIsMentioned
open Catalog

def paragraph23 : List String := ["בהי", "לא", "ליכתוב", "לא", "ליכתוב", "רחמנא", "בשור", "ותיתי", "מהנך", "מה", "להנך", "שכן", "נתרבו", "אצל", "פסחים"]
def paragraph24 : List String := ["לא", "לכתוב", "בכשב", "ותיתי", "מהנך", "מה", "להנך", "שכן", "נתרבו", "אצל", "עבודת", "כוכבים", "בציבור"]
def paragraph25 : List String := ["לא", "ניכתוב", "רחמנא", "בעז", "ותיתי", "מהנך", "מה", "להנך", "שכן", "יש", "בהן", "צד", "רבוי", "אצל", "מזבח", "הילכך", "צריכי"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
inductive Animal where
  | cattle | sheep | goat
  deriving DecidableEq
inductive Reason where
  | paschal | communal | extra
  deriving DecidableEq
def has : Animal → Reason → Bool
  | .cattle, .paschal | .sheep, .communal | .goat, .extra => false
  | _, _ => true
def blocks (a : Animal) (f : Reason) :=
  !has a f && (a == .cattle || has .cattle f) &&
    (a == .sheep || has .sheep f) && (a == .goat || has .goat f)

theorem textualCase (r : Reason) :
    ((words.drop 3).take 4 = ["לא", "ליכתוב", "רחמנא", "בשור"] ∧
     (words.drop 11).take 4 = ["שכן", "נתרבו", "אצל", "פסחים"] ∧
     (words.drop 15).take 3 = ["לא", "לכתוב", "בכשב"] ∧
     (words.drop 22).take 6 = ["שכן", "נתרבו", "אצל", "עבודת", "כוכבים", "בציבור"]) ∧
    ((blocks .cattle r = true ↔ r = .paschal) ∧ (blocks .sheep r = true ↔ r = .communal)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Animal) :
    ((words.drop 28).take 4 = ["לא", "ניכתוב", "רחמנא", "בעז"] ∧
     (words.drop 36).take 9 = ["שכן", "יש", "בהן", "צד", "רבוי", "אצל", "מזבח", "הילכך", "צריכי"]) ∧
    (∃ r : Reason, blocks a r = true ∧ ∀ t : Reason, blocks a t = true → t = r) := by
  refine ⟨by decide, ?_⟩
  cases a
  · exact ⟨.paschal, by decide, by intro t; cases t <;> decide⟩
  · exact ⟨.communal, by decide, by intro t; cases t <;> decide⟩
  · exact ⟨.extra, by decide, by intro t; cases t <;> decide⟩

end Talmud.WhyEachOfThreeSpeciesIsMentioned
