import VerifiedTalmud.Catalog
/-! 33b:21–24. The first flag marks a city walled before it was settled. The second marks a wall built by gentiles before the conquest. Only a wall that gentiles built before the conquest. Rav Yosef son of Rav Sala Ḥasida, who has no catalog entry, then explains before Rav Pappa that such cities could have fallen to the Levites by lot. -/
namespace Talmud.LeviteCitiesAndTheWall
open Catalog

def paragraph21 : List String := ["וכי", "האי", "גוונא", "מי", "הויא", "חומה", "והתניא", "(ויקרא", "כה,", "כט)", "ואיש", "כי", "ימכר", "בית", "מושב", "עיר", "חומה", "שהוקף", "ולבסוף", "ישב", "ולא", "שישב", "ולבסוף", "הוקף"]
def paragraph22 : List String := ["יכול", "אפילו", "הקיפוה", "ישראל", "נאמר", "כאן", "חומה", "ונאמר", "להלן", "חומה", "מה", "להלן", "עובדי", "כוכבים", "אף", "כאן", "עובדי", "כוכבים"]
def paragraph23 : List String := ["יכול", "אפילו", "הקיפוה", "עובדי", "כוכבים", "לאחר", "מכן", "נאמר", "להלן", "חומה", "ונאמר", "כאן", "חומה", "מה", "להלן", "עובדי", "כוכבים", "קודם", "לכן", "אף", "כאן", "עובדי", "כוכבים", "קודם", "לכן"]
def paragraph24 : List String := ["תרגמה", "רב", "יוסף", "בריה", "דרב", "סלא", "חסידא", "קמיה", "דרב", "פפא", "כגון", "שנפלו", "להן"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev walledCity (walledBeforeSettled gentileWallBeforeConquest : Bool) := walledBeforeSettled && gentileWallBeforeConquest

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 74).take 3 = ["קמיה", "דרב", "פפא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 17).take 7 = ["שהוקף", "ולבסוף", "ישב", "ולא", "שישב", "ולבסוף", "הוקף"]) ∧
    (walledCity false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 55).take 12 = ["מה", "להלן", "עובדי", "כוכבים", "קודם", "לכן", "אף", "כאן", "עובדי", "כוכבים", "קודם", "לכן"]) ∧
    (walledCity true false = false ∧ walledCity true true = true ∧ walledCity s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LeviteCitiesAndTheWall
