import VerifiedTalmud.Catalog
/-! 41b:7–8. The first flag marks food that comes because of the meal, the second that it is eaten during the meal. Such food needs no blessing before or after; other food during the meal needs one before only; after the meal, both. The first flag marks bread at the meal, the second wine. Bread exempts the foods of the meal, but wine is different and needs its own blessing. -/
namespace Talmud.BreadExemptsButNotWine
open Catalog

def paragraph7 : List String := ["אמר", "רב", "פפא", "הלכתא", "דברים", "הבאים", "מחמת", "הסעודה", "בתוך", "הסעודה", "אין", "טעונים", "ברכה", "לא", "לפניהם", "ולא", "לאחריהם", "ושלא", "מחמת", "הסעודה", "בתוך", "הסעודה", "טעונים", "ברכה", "לפניהם", "ואין", "טעונים", "ברכה", "לאחריהם", "לאחר", "הסעודה", "טעונים", "ברכה", "בין", "לפניהם", "בין", "לאחריהם"]
def paragraph8 : List String := ["שאלו", "את", "בן", "זומא", "מפני", "מה", "אמרו", "דברים", "הבאים", "מחמת", "הסעודה", "בתוך", "הסעודה", "אינם", "טעונים", "ברכה", "לא", "לפניהם", "ולא", "לאחריהם", "אמר", "להם", "הואיל", "ופת", "פוטרתן", "אי", "הכי", "יין", "נמי", "נפטריה", "פת", "שאני", "יין"]

def words : List String := paragraph7 ++ paragraph8
abbrev blessingBefore (dueToMeal duringMeal : Bool) : Bool := !(dueToMeal && duringMeal)
abbrev blessingAfter (_dueToMeal duringMeal : Bool) : Bool := !duringMeal
abbrev exempted (breadPresent isWine : Bool) : Bool := breadPresent && !isWine

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «shimon-b-zoma» then decide ((words.drop 38).take 3 = ["את", "בן", "זומא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     (words.drop 10).take 7 = ["אין", "טעונים", "ברכה", "לא", "לפניהם", "ולא", "לאחריהם"]) ∧
    (blessingBefore true true = false ∧ blessingBefore false true = true ∧ blessingAfter d true = false ∧ blessingAfter d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     (words.drop 59).take 3 = ["הואיל", "ופת", "פוטרתן"]) ∧
    (exempted true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BreadExemptsButNotWine
