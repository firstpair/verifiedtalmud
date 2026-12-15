import VerifiedTalmud.Catalog
/-! 68b:15–16. The flags mark that the case is stated explicitly in the mishna and that it is a case the word might add. The left hand and the night are taught explicitly, so “all” is not needed for them. The flags mark that the bird was first fit and that its disqualification occurred within the sanctuary. Such a bird does not defile; one disqualified elsewhere does. On Rabbi Yochanan’s view “all” adds pinching by a non-priest; Rav’s use of the word is left open by the passage. -/
namespace Talmud.AllAddsTheNonPriest
open Catalog

def paragraph15 : List String := ["לאו", "לאיתויי", "שמאל", "ולילה", "שמאל", "ולילה", "בהדיא", "קתני", "תני", "והדר", "מפרש"]
def paragraph16 : List String := ["תא", "שמע", "זה", "הכלל", "כל", "שהיה", "פסולו", "בקודש", "אינו", "מטמא", "בגדים", "אבית", "הבליעה", "בשלמא", "לרבי", "יוחנן", "כל", "לאיתויי", "זר", "אלא", "לרב", "לאיתויי", "מאי"]

def words : List String := paragraph15 ++ paragraph16
abbrev kolNeeded (explicitInMishna isCase : Bool) : Bool := isCase && !explicitInMishna
abbrev defilesThroat (fitAtFirst disqualifiedInside : Bool) : Bool := !(fitAtFirst && disqualifiedInside)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 3 = ["בשלמא", "לרבי", "יוחנן"]) else
  if p = «rav» then decide ((words.drop 30).take 3 = ["אלא", "לרב", "לאיתויי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 4 = ["שמאל", "ולילה", "בהדיא", "קתני"]) ∧
    (kolNeeded true c = false ∧ kolNeeded false true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 7 = ["כל", "שהיה", "פסולו", "בקודש", "אינו", "מטמא", "בגדים"]) ∧
    (defilesThroat true true = false ∧ defilesThroat f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AllAddsTheNonPriest
