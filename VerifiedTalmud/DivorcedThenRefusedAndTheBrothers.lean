import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 108b:16–18. Version 1 is the first report of his statement; the flag marks the husband who divorced her rather than his brother. In version 2 the brothers are forbidden by a decree, like the husband himself. -/
namespace Talmud.DivorcedThenRefusedAndTheBrothers
open Catalog

def paragraph16 : List String := ["אמר", "רב", "יצחק", "בר", "אשיאן", "ומודה", "רב", "שמותרת", "לאחיו", "של", "זה", "שנאסרה", "עליו"]
def paragraph17 : List String := ["פשיטא", "הוא", "ניהו", "דמכרת", "ברמיזותיו", "וקריצותיו", "אבל", "אחיו", "לא", "מהו", "דתימא", "ליגזר", "האי", "אטו", "האי", "קמ\"ל"]
def paragraph18 : List String := ["ואיכא", "דאמרי", "אמר", "רב", "יצחק", "בר", "אשיאן", "כשם", "שאסורה", "לו", "כך", "אסורה", "לאחין", "והא", "אינה", "מכרת", "בקריצותיהם", "ורמיזותיהם", "גזירה", "אחיו", "אטו", "הוא:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev forbiddenTo (formerHusband : Bool) (version : Nat) := formerHusband || decide (version = 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-ashian» then decide ((words.drop 1).take 4 = ["רב", "יצחק", "בר", "אשיאן"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-ashian» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 8 = ["ומודה", "רב", "שמותרת", "לאחיו", "של", "זה", "שנאסרה", "עליו"]) ∧
    (forbiddenTo false 1 = false ∧ forbiddenTo true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rav-yitzhak-b-ashian» = true ∧
     inPassage «rav» = true ∧
     (words.drop 36).take 6 = ["כשם", "שאסורה", "לו", "כך", "אסורה", "לאחין"]) ∧
    (forbiddenTo h 2 = true ∧ forbiddenTo h 1 = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DivorcedThenRefusedAndTheBrothers
