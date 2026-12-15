import VerifiedTalmud.Catalog
/-! 83a:12–13. The first flag says teruma shares more features with untithed produce than notar does, the second that Ravina’s rule applies. If teruma is more alike, the penalty is death at the hand of Heaven, as for teruma, and not karet, as for notar. When the features balance, Ravina derives a desecration written in the plural from the desecration written in the plural, which is teruma; so teruma is the source either way. Ravina is entered under the catalog’s ravina-(i), which holds all his references. -/
namespace Talmud.TevelDeathFromTerumaNotNotar
open Catalog

def paragraph12 : List String := ["מסתברא", "מתרומה", "הוה", "ליה", "למילף", "שכן", "תרומה", "חוצה", "לארץ", "הותרה", "ברבים", "פירות", "פיגול", "ונותר"]
def paragraph13 : List String := ["אדרבה", "מנותר", "הוה", "ליה", "למילף", "שכן", "פסול", "אוכל", "אין", "לו", "היתר", "במקוה", "הנך", "נפישן", "רבינא", "אמר", "חילול", "דרבים", "מחילול", "דרבים", "עדיף"]

def words : List String := paragraph12 ++ paragraph13
abbrev learnsFromTeruma (terumaMoreAlike ravinaRule : Bool) : Bool := terumaMoreAlike || ravinaRule

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 28).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 5 = ["מסתברא", "מתרומה", "הוה", "ליה", "למילף"]) ∧
    (learnsFromTeruma true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (x : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 30).take 5 = ["חילול", "דרבים", "מחילול", "דרבים", "עדיף"]) ∧
    (learnsFromTeruma false true = true ∧ learnsFromTeruma false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TevelDeathFromTerumaNotNotar
