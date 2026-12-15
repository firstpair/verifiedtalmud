import VerifiedTalmud.Catalog
/-! 47b:4–6. For a field sold to a gentile, the sequence begins with bringing first fruits under Torah law. The first ordinance suspends the practice. A rule restoring the practice gives the same final observation for either initial assumption. Rav Ashi supplies the history starting with obligation. -/
namespace Talmud.TwoOrdinancesForFirstFruits
open Catalog

def paragraph4 : List String := ["אמר", "רב", "חייא", "בר", "אבין", "ת\"ש", "המוכר", "שדהו", "לעובד", "כוכבים", "לוקח", "ומביא", "ביכורים", "מפני", "תיקון", "העולם", "מפני", "תיקון", "העולם", "אין", "מדאורייתא", "לא"]
def paragraph5 : List String := ["אמר", "רב", "אשי", "שתי", "תקנות", "הוו", "מעיקרא", "הוו", "מייתי", "מדאורייתא", "כיון", "דחזו", "דקא", "מקרי", "ומזבני", "דסברי", "בקדושתייהו", "קיימן", "תקינו", "להו", "דלא", "ליתו"]
def paragraph6 : List String := ["כיון", "דחזו", "דמאן", "דלא", "סגי", "ליה", "מזבן", "וקא", "משתקען", "ביד", "עובדי", "כוכבים", "הדר", "תקינו", "להו", "דליתו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev stages (initial : Bool) := [initial,false,true]

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 1).take 4 = ["רב", "חייא", "בר", "אבין"]) else
  if p = «rav-ashi» then decide ((words.drop 23).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 28).take 4 = ["מעיקרא", "הוו", "מייתי", "מדאורייתא"] ∧
     (words.drop 40).take 4 = ["תקינו", "להו", "דלא", "ליתו"]) ∧
    ((stages true).take 2 = [true,false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 6 = ["מפני", "תיקון", "העולם", "אין", "מדאורייתא", "לא"] ∧
     (words.drop 56).take 4 = ["הדר", "תקינו", "להו", "דליתו"]) ∧
    ((stages b).getLast? = some true ∧ (stages true).head? ≠ (stages false).head?) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoOrdinancesForFirstFruits
