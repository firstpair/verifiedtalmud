import VerifiedTalmud.Catalog
/-! 109b:11–12. The flag marks Abaye’s side. Rav Yosef thought the case of the palm tree was that of the mishna; Abaye said to him that the cases are not alike. The flags mark that the tree is held by the heirs jointly and that each could put her off. In the mishna each owner can deflect the claim; here the palm tree is in all their hands, so they give her a tree and divide anew. -/
namespace Talmud.PalmTreeForTheDaughter
open Catalog

def paragraph11 : List String := ["ההוא", "דאמר", "להו", "דיקלא", "לברת", "אזול", "יתמי", "פלוג", "לנכסי", "לא", "יהבו", "לה", "דיקלא", "סבר", "רב", "יוסף", "למימר", "היינו", "מתניתין"]
def paragraph12 : List String := ["א\"ל", "אביי", "מי", "דמי", "התם", "כל", "חד", "וחד", "מצי", "מדחי", "ליה", "הכא", "דיקלא", "גבייהו", "הוא", "מאי", "תקנתייהו", "ליתבו", "לה", "דיקלא", "וליהדרו", "וליפלגו", "מרישא:"]

def words : List String := paragraph11 ++ paragraph12
abbrev comparedBy (abayeView : Bool) : Person := if abayeView then «abaye» else «rav-yosef-b-chiyya»
abbrev redivide (treeWithHeirs eachCanDeflect : Bool) : Bool := treeWithHeirs && !eachCanDeflect

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 14).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 20).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 6 = ["סבר", "רב", "יוסף", "למימר", "היינו", "מתניתין"]) ∧
    (comparedBy false = «rav-yosef-b-chiyya» ∧ comparedBy true = «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 34).take 7 = ["מאי", "תקנתייהו", "ליתבו", "לה", "דיקלא", "וליהדרו", "וליפלגו"]) ∧
    (redivide t e = true ↔ t = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases e <;> decide

end Talmud.PalmTreeForTheDaughter
