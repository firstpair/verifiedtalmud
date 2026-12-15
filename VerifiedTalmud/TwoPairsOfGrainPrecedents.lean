import VerifiedTalmud.Catalog
/-! 5a:5–7. Intact refers to the grain remaining identifiable in the form contrasted with bread. Included denotes the passage’s inclusion among meal offerings. Only parched grain combines that trait with remaining identifiable. -/
namespace Talmud.TwoPairsOfGrainPrecedents
open Catalog

def paragraph5 : List String := ["נכתוב", "קלי", "ולא", "לכתוב", "לחם", "ונילף", "מקלי", "לחם", "מקלי", "לא", "אתי", "משום", "דקלי", "איתיה", "בעיניה", "לחם", "לא", "איתיה", "בעיניה", "כרמל", "מקלי", "לא", "אתי", "משום", "דקלי", "נתרבה", "אצל", "מנחות", "כרמל", "לא", "נתרבה", "אצל", "מנחות"]
def paragraph6 : List String := ["נכתוב", "כרמל", "ונילף", "לחם", "וקלי", "מיניה", "איכא", "למיפרך", "מה", "לכרמל", "שכן", "לא", "נשתנה", "מברייתו", "מן", "חד", "לא", "ילפי", "נילף", "חדא", "מן", "תרין"]
def paragraph7 : List String := ["לא", "נכתוב", "קרא", "לחם", "ונילף", "מקלי", "וכרמל", "איכא", "למיפרך", "מה", "לקלי", "וכרמל", "דאיתנהון", "בעיניהון", "לא", "נכתוב", "קרא", "כרמל", "ונילף", "מלחם", "וקלי", "איכא", "למיפרך", "מה", "ללחם", "וקלי", "שכן", "נתרבו", "אצל", "מנחות"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
inductive Grain where | bread | parched | fresh deriving DecidableEq
open Grain
abbrev intact (g : Grain) := g ≠ bread
abbrev included (g : Grain) := g ≠ fresh

theorem textualCase  :
    ((words.drop 64).take 5 = ["מה", "לקלי", "וכרמל", "דאיתנהון", "בעיניהון"]) ∧
    (intact parched ∧ intact fresh ∧ ¬ intact bread) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Grain) :
    ((words.drop 78).take 7 = ["מה", "ללחם", "וקלי", "שכן", "נתרבו", "אצל", "מנחות"]) ∧
    ((intact g ∧ included g) ↔ g = parched) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TwoPairsOfGrainPrecedents
