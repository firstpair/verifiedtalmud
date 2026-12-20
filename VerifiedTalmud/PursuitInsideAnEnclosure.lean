import VerifiedTalmud.Catalog
/-! 23b:11–12, 23b:13. Limit the comparison to the ponds and animal or bird enclosures initially described. The permissions move together, with opposite values in the two cases. Complete Rabban Shimon ben Gamliel’s rule across the page boundary. The first trapping result is recovered exactly when the need for further pursuit matches the fish example. This comparison makes no further claim about feeding. -/
namespace Talmud.PursuitInsideAnEnclosure
open Catalog

def paragraph11 : List String := ["מתני׳", "אין", "צדין", "דגים", "מן", "הביברים", "ביו\"ט", "ואין", "נותנין", "לפניהם", "מזונות"]
def paragraph12 : List String := ["אבל", "צדין", "חיה", "ועוף", "מן", "הביברין", "ונותנין", "לפניהם", "מזונות"]
def paragraph13 : List String := ["רשב\"ג", "אומר", "לא", "כל", "הביברין", "שוין", "זה", "הכלל", "כל"]
def context24ap1 : List String := ["המחוסר", "צידה", "אסור", "ושאינו", "מחוסר", "צידה", "מותר:"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13

def pair (fish : Bool) := (!fish, !fish)
def mayCatch (pursuit : Bool) := !pursuit

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 20).take 1 = ["רשב\"ג"]) else
  false

theorem distinction (fish : Bool) :
    ((words.drop 1).take 10 = ["אין", "צדין", "דגים", "מן", "הביברים", "ביו\"ט", "ואין", "נותנין", "לפניהם", "מזונות"] ∧
     (words.drop 11).take 9 = ["אבל", "צדין", "חיה", "ועוף", "מן", "הביברין", "ונותנין", "לפניהם", "מזונות"]) ∧
    ((pair fish).1 = (pair fish).2 ∧ pair fish ≠ pair (!fish)) := by
  refine ⟨by decide, ?_⟩
  cases fish <;> decide

theorem criterion (needsPursuit fish : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context24ap1.drop 0).take 7 = ["המחוסר", "צידה", "אסור", "ושאינו", "מחוסר", "צידה", "מותר:"] ∧
     (words.drop 22).take 7 = ["לא", "כל", "הביברין", "שוין", "זה", "הכלל", "כל"]) ∧
    (mayCatch needsPursuit = (pair fish).1 ↔ needsPursuit = fish) := by
  refine ⟨by decide, ?_⟩
  cases needsPursuit <;> cases fish <;> decide

end Talmud.PursuitInsideAnEnclosure
