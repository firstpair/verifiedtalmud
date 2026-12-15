import VerifiedTalmud.Catalog
/-! 4b:12–13. The flags mark that the generalization is complete and that Ravina’s view is followed. On the first answer an incomplete generalization yields no derivation. Same flags. Ravina holds that one derives by generalization and detail even from an incomplete generalization. Plain Ravina is entered as ravina-(i) by the project convention. -/
namespace Talmud.RavinaOnTheIncompleteGeneralization
open Catalog

def paragraph12 : List String := ["אי", "כתיב", "יעשה", "שלמים", "זבח", "כדקאמרת", "השתא", "דכתיב", "יעשה", "זבח", "שלמים", "הוה", "ליה", "כלל", "שאינו", "מלא", "וכל", "כלל", "שאינו", "מלא", "אין", "דנין", "אותו", "בכלל", "ופרט"]
def paragraph13 : List String := ["רבינא", "אמר", "לעולם", "דנין", "ולה", "חזר", "וכלל"]

def words : List String := paragraph12 ++ paragraph13
abbrev deriveByRule (complete ravinaView : Bool) : Bool := complete || ravinaView

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 25).take 1 = ["רבינא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 16).take 9 = ["וכל", "כלל", "שאינו", "מלא", "אין", "דנין", "אותו", "בכלל", "ופרט"]) ∧
    (deriveByRule c false = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 25).take 4 = ["רבינא", "אמר", "לעולם", "דנין"]) ∧
    (deriveByRule c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RavinaOnTheIncompleteGeneralization
