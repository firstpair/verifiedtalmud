import VerifiedTalmud.Catalog
import VerifiedTalmud.TheMiddleStepAndOppositeCorners
/-! 15b:1, 15b:2, 15b:3–4, 15b:5. The proposed reading supplies a counterexample involving a midpoint. Reading the expression as the surface of the altar removes the height inference. Retain the ordinary first corner from Tamid. Rabbi Shimon Ish HaMitzpa separates the two faces at the second corner, increasing the placement count without changing which pair of faces is second. For the alternatives given, the southeast lacks the base and the southwest loses priority on the prescribed approach. Check that either deficiency excludes a starting corner. Take the daily burnt offering as primary. Adding a sin-offering feature to the later placement preserves the first combined placement but changes the total. -/
namespace Talmud.WhichCornerComesFirst
open Catalog

def paragraph1 : List String := ["אגופיה", "דמזבח", "דכתיב", "(שמות", "כד,", "י)", "וכעצם", "השמים", "לטהר"]
def paragraph2 : List String := ["מאי", "שנא", "דיהיב", "עולה", "ברישא", "והדר", "יהיב", "דחטאת", "ניתיב", "ברישא", "דחטאת", "והדר", "ניתיב", "דעולה", "כיון", "דעולה", "היא", "היא", "קדמה", "ברישא"]
def paragraph3 : List String := ["ומאי", "שנא", "דיהיב", "מזרחית", "צפונית", "ומערבית", "דרומית", "ניתיב", "דרומית", "מזרחית", "והדר", "צפונית", "מערבית", "אמרי", "עולה", "טעונה", "יסוד", "וקרן", "דרומית", "מזרחית", "לא", "הוה", "ליה", "יסוד"]
def paragraph4 : List String := ["מאי", "שנא", "דיהיב", "ברישא", "מזרחית", "צפונית", "והדר", "מערבית", "דרומית", "ניתיב", "ברישא", "מערבית", "דרומית", "והדר", "מזרחית", "צפונית", "כיון", "דאמר", "מר", "כל", "פינות", "שאתה", "פונה", "לא", "יהו", "אלא", "דרך", "ימין", "למזרח", "ברישא", "בההוא", "פגע"]
def paragraph5 : List String := ["וממאי", "דבעולה", "הוא", "דקאמר", "רחמנא", "עביד", "בה", "מעשה", "חטאת", "ודילמא", "בחטאת", "הוא", "דקאמר", "רחמנא", "עביד", "בה", "מעשה", "עולה", "לא", "ס\"ד", "דכתיב", "(במדבר", "כח,", "טו)", "על", "עולת", "התמיד", "יעשה", "ונסכו", "מאי", "קאמר", "רחמנא", "מידי", "דחטאת", "שדי", "אעולה"]
def context15ap16 : List String := ["אמר", "רבה", "בר", "שילא", "לא"]
def context15ap15 : List String := ["ולא", "והתנן", "הזה", "ממנו", "על", "טהרו", "של", "מזבח", "שבע", "פעמים", "מאי", "לאו", "אפלגיה", "דמזבח", "כדאמרי", "אינשי", "טהר", "טיהרא", "הוא", "פלגא", "דיומא"]
def context15ap8 : List String := ["גופא", "בא", "לו", "לקרן", "מזרחית", "צפונית", "נותן", "מזרחית", "צפונית", "מערבית", "דרומית", "נותן", "מערבית", "דרומית", "ותני", "עלה", "ר\"ש", "איש", "המצפה", "משנה", "בתמיד", "בא", "לו", "לקרן", "מזרחית", "צפונית", "נותן", "מזרחית", "צפונית", "מערבית", "דרומית", "נותן", "מערבה", "ואח\"כ", "נותן", "דרומה", "מ\"ט", "דר\"ש", "איש", "המצפה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5

open TheMiddleStepAndOppositeCorners
def placements (combinedFirst combinedLast : Bool) : Nat :=
  (if combinedFirst then 1 else 2) + (if combinedLast then 1 else 2)
def startOK (withBase firstReached : Bool) := withBase && firstReached

def inPassage (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((context15ap16.drop 0).take 4 = ["אמר", "רבה", "בר", "שילא"]) else
  if p = «rebbi-simeon-from-mitzpeh» then decide ((context15ap8.drop 16).take 3 = ["ר\"ש", "איש", "המצפה"]) else
  false

theorem onTheAltar (seven midpoint : Bool) :
    (inPassage «rabba-bar-sheila» = true ∧
     (context15ap15.drop 10).take 4 = ["מאי", "לאו", "אפלגיה", "דמזבח"] ∧
     (words.drop 0).take 2 = ["אגופיה", "דמזבח"]) ∧
    ((seven && midpoint) ≠ seven ↔ seven = true ∧ midpoint = false) := by
  refine ⟨by decide, ?_⟩
  cases seven <;> cases midpoint <;> decide

theorem differentPlacement :
    (inPassage «rebbi-simeon-from-mitzpeh» = true ∧
     (context15ap8.drop 31).take 5 = ["נותן", "מערבה", "ואח\"כ", "נותן", "דרומה"] ∧
     (words.drop 23).take 6 = ["כיון", "דעולה", "היא", "היא", "קדמה", "ברישא"]) ∧
    (placements true false = placements true true + 1 ∧ secondCorner .west = true ∧ secondCorner .south = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem baseThenOrder :
    (inPassage «rebbi-simeon-from-mitzpeh» = true ∧
     (words.drop 46).take 7 = ["וקרן", "דרומית", "מזרחית", "לא", "הוה", "ליה", "יסוד"] ∧
     (words.drop 81).take 4 = ["למזרח", "ברישא", "בההוא", "פגע"]) ∧
    (startOK true true = true ∧ startOK false true = false ∧ startOK true false = false ∧ firstCorner .east = true ∧ firstCorner .north = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem directionOfBorrowing (split : Bool) :
    (inPassage «rebbi-simeon-from-mitzpeh» = true ∧
     (words.drop 117).take 4 = ["מידי", "דחטאת", "שדי", "אעולה"]) ∧
    (placements true split ≠ placements true true ↔ split = false) := by
  refine ⟨by decide, ?_⟩
  cases split <;> decide

end Talmud.WhichCornerComesFirst
