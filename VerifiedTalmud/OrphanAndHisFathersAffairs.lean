import VerifiedTalmud.Catalog
/-! 31a:24–25. The child said he had neither witnesses nor proof. One who denied having evidence is normally barred. Rav Naḥman says all agree that a child does not know his father’s affairs, so his denial does not bar him. -/
namespace Talmud.OrphanAndHisFathersAffairs
open Catalog

def paragraph24 : List String := ["ההוא", "ינוקא", "דתבעוהו", "לדינא", "קמיה", "דרב", "נחמן", "א\"ל", "אית", "לך", "סהדי", "א\"ל", "לא", "אית", "לך", "ראיה", "א\"ל", "לא", "חייביה", "רב", "נחמן"]
def paragraph25 : List String := ["הוה", "קא", "בכי", "ואזיל", "שמעוהו", "הנך", "אינשי", "אמרו", "ליה", "אנן", "ידעינן", "במילי", "דאבוך", "אמר", "רב", "נחמן", "בהא", "אפילו", "רבנן", "מודו", "דינוקא", "במילי", "דאבוה", "לא", "ידע"]

def words : List String := paragraph24 ++ paragraph25
abbrev liableAtFirst (witnesses proof : Bool) := !witnesses && !proof
abbrev mayBringLater (deniedHaving minorHeir : Bool) := !deniedHaving || minorHeir

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (w p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 3 = ["אית", "לך", "סהדי"] ∧
     (words.drop 13).take 3 = ["אית", "לך", "ראיה"] ∧
     (words.drop 18).take 3 = ["חייביה", "רב", "נחמן"]) ∧
    (liableAtFirst w p = true ↔ w = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 41).take 5 = ["דינוקא", "במילי", "דאבוה", "לא", "ידע"]) ∧
    (mayBringLater true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OrphanAndHisFathersAffairs
