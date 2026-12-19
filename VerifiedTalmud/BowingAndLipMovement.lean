import VerifiedTalmud.Catalog
/-! 3b:30. Rabbi Yoḥanan counts bodily bending as action. If physical motion were all that mattered, ordinary articulation would meet the same criterion. At 4a:1 Rava distinguishes the blasphemer case by its dependence on what is in the heart. Fixed motion alone does not settle this category. -/
namespace Talmud.BowingAndLipMovement
open Catalog

def words : List String := ["לר'", "יוחנן", "דאמר", "כפיפת", "קומתו", "הוי", "מעשה", "עקימת"]

def context4ap1 : List String := ["שפתיו", "נהוי", "מעשה", "גבי", "מגדף", "אמר", "רבא", "שאני", "מגדף", "הואיל", "וישנו", "בלב", "אבל", "בעלמא", "עקימת", "שפתיו", "הוי", "מעשה"]
def countsAsAct (movement inwardDependent : Bool) :=
  movement && !inwardDependent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["לר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["כפיפת", "קומתו", "הוי", "מעשה"]) ∧
    ((context4ap1.drop 0).take 12 = ["שפתיו", "נהוי", "מעשה", "גבי", "מגדף", "אמר", "רבא", "שאני", "מגדף", "הואיל", "וישנו", "בלב"] ∧ (countsAsAct true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (inner : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 3 = ["הוי", "מעשה", "עקימת"]) ∧
    ((context4ap1.drop 0).take 12 = ["שפתיו", "נהוי", "מעשה", "גבי", "מגדף", "אמר", "רבא", "שאני", "מגדף", "הואיל", "וישנו", "בלב"] ∧ (countsAsAct true inner = false ↔ inner = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases inner <;> decide

end Talmud.BowingAndLipMovement
