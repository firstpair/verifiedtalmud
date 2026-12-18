import VerifiedTalmud.Catalog
/-! 56a:9. This is Shmuel’s reading at 56a:8, answering the difficulty raised against him and not against Rav at 56a:7. The yavam’s wife always eats. The husband’s wife eats only if he was not a deaf-mute from the outset. -/
namespace Talmud.DeafFromTheOutset
open Catalog

def words : List String := ["ומאי", "בזו", "דאילו", "בעל", "חרש", "מעיקרא", "לא", "אוכלת", "ואילו", "יבם", "חרש", "מעיקרא", "אכלה"]

def context56ap8 : List String := ["אמר", "לך", "שמואל", "אימא", "הכי", "ולא", "הספיק", "לכונסה", "עד", "שנתחרש", "אינה", "אוכלת", "בתרומה", "כנס", "ואח\"כ", "נתחרש", "אוכלת", "מת", "ונפלה", "לפני", "יבם", "חרש", "אוכלת"]
def context56ap7 : List String := ["בשלמא", "לרב", "ניחא", "אלא", "לשמואל", "קשיא"]
abbrev eats2177 (yavam deafFromStart : Bool) := yavam || !deafFromStart
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context56ap8.drop 2).take 1 = ["שמואל"]) else
  if p = «rav» then decide ((context56ap7.drop 1).take 1 = ["לרב"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 11 = ["דאילו", "בעל", "חרש", "מעיקרא", "לא", "אוכלת", "ואילו", "יבם", "חרש", "מעיקרא", "אכלה"]) ∧
    (eats2177 false true = false ∧ eats2177 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 2 = ["ומאי", "בזו"]) ∧
    (eats2177 true d = true ∧ (eats2177 false d = true ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeafFromTheOutset
