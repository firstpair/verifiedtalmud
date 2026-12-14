import VerifiedTalmud.Catalog
/-! 144b:10–11. The first flag says the father sent the gift expressly in the son’s name; the second says the case is one of levirate marriage. For Rabbi Asi an unspecified gift returns to the common estate and a specified one to the son. He sets it in a levirate case: the levir does not take prospective property as he takes property in hand, so the returned gift goes to the common estate. -/
namespace Talmud.GroomsmansGiftsSpecifiedOrNot
open Catalog

def paragraph10 : List String := ["רבי", "אסי", "אמר", "לא", "קשיא", "כאן", "בסתם", "כאן", "במפרש", "כדתניא", "שלח", "לו", "אביו", "שושבינות", "כשהיא", "חוזרת", "חוזרת", "לו", "שלח", "אביו", "שושבינות", "סתם", "כשהיא", "חוזרת", "חוזרת", "לאמצע"]
def paragraph11 : List String := ["ושמואל", "אמר", "הכא", "ביבם", "עסקינן", "שאינו", "נוטל", "בראוי", "כבמוחזק"]

def words : List String := paragraph10 ++ paragraph11
abbrev toMiddle (specifiedForSon levirCase : Bool) : Bool := !specifiedForSon || levirCase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 0).take 4 = ["רבי", "אסי", "אמר", "לא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 3 = ["ושמואל", "אמר", "הכא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 4 = ["כאן", "בסתם", "כאן", "במפרש"]) ∧
    (toMiddle false false = true ∧ toMiddle true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 7 = ["הכא", "ביבם", "עסקינן", "שאינו", "נוטל", "בראוי", "כבמוחזק"]) ∧
    (toMiddle true true = true ∧ toMiddle false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GroomsmansGiftsSpecifiedOrNot
