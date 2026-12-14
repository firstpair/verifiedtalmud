import VerifiedTalmud.Catalog
/-! 111b:9–10. The flags record whether the man stands in a fortunate hour and whether he walks on the side of the demon. Abaye placed on that side only the one whose hour was favorable, and moved Rav Huna son of Rav Yehoshua away from it. The number is the day of the month of Tammuz. From the first to the sixteenth they are certainly found; after that it is uncertain. -/
namespace Talmud.DemonOnTheLeft
open Catalog

def paragraph9 : List String := ["אביי", "הוה", "שקיל", "ואזיל", "ואזיל", "רב", "פפא", "מימיניה", "ורב", "הונא", "בריה", "דרב", "יהושע", "משמאליה", "חזייה", "לההוא", "קטב", "מרירי", "דקא", "אתי", "לאפיה", "דשמאליה", "אהדרא", "לרב", "פפא", "לשמאליה", "ולרב", "הונא", "בריה", "דרב", "יהושע", "לימיניה", "אמר", "ליה", "רב", "פפא", "אנא", "מאי", "שנא", "דלא", "חשש", "לי", "אמר", "ליה", "את", "שעתא", "קיימת", "לך"]
def paragraph10 : List String := ["מחד", "בתמוז", "עד", "שיתסר", "ביה", "ודאי", "שכיחי", "מכאן", "ואילך", "ספק", "שכיחי", "ספק", "לא", "שכיחי", "ומשתכחי", "בטולי", "דחצבא", "דלא", "חצב", "גרמידא", "ובטולי", "דצפרא", "ופניא", "דלא", "הוי", "גרמידא", "ועיקר", "בטולי", "דבית", "הכסא"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayFaceDemon (fortunateHour sideOfDemon : Bool) := fortunateHour || !sideOfDemon
abbrev certain (day : Nat) : Bool := decide (1 ≤ day ∧ day ≤ 16)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rav-pappa» then decide ((words.drop 5).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 8).take 5 = ["ורב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 44).take 4 = ["את", "שעתא", "קיימת", "לך"]) ∧
    (mayFaceDemon f true = f ∧ mayFaceDemon f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 48).take 7 = ["מחד", "בתמוז", "עד", "שיתסר", "ביה", "ודאי", "שכיחי"]) ∧
    (d ≥ 1 → d ≤ 16 → certain d = true) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  simp only [certain, decide_eq_true_eq]
  omega

end Talmud.DemonOnTheLeft
