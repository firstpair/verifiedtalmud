import VerifiedTalmud.Catalog
/-! 5a:11–12. The flags mark whether a precedent supports assessment by the organ’s significance and whether one opposes it. Rabba asks whether such a pledge is assessed by the significance of the head; a single precedent would settle it. Each side has an argument from what “we have not found”, so the precedents balance and the dilemma stands unresolved (teiku). -/
namespace Talmud.ValueOfMyHeadForTheAltar
open Catalog

def paragraph11 : List String := ["גופא", "בעי", "רבה", "דמי", "ראשי", "לגבי", "מזבח", "מהו", "נידון", "בכבודו", "או", "אינו", "נידון", "בכבודו"]
def paragraph12 : List String := ["לא", "אשכחן", "בדמים", "דאינו", "נידון", "בכבודו", "או", "דלמא", "לא", "אשכחן", "לגבי", "מזבח", "דנידון", "בכבודו", "תיקו"]

def words : List String := paragraph11 ++ paragraph12
abbrev settled (precedentFor precedentAgainst : Bool) : Bool := precedentFor != precedentAgainst

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 1 = ["רבה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 6 = ["נידון", "בכבודו", "או", "אינו", "נידון", "בכבודו"]) ∧
    (settled true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 28).take 1 = ["תיקו"]) ∧
    (settled p p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ValueOfMyHeadForTheAltar
