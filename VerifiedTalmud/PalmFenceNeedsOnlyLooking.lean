import VerifiedTalmud.Catalog
/-! 4b:6. The first flag says the partition is of palm branches, the second that one follows Abaye. Abaye says a palm fence has no remedy except a document. Ravina: the mishna speaks of palm branches to exclude Abaye’s view; inspecting the fence suffices, with no document. -/
namespace Talmud.PalmFenceNeedsOnlyLooking
open Catalog

def words : List String := ["אמר", "ליה", "בשלמא", "רישא", "תנא", "דינא", "ומשום", "דינא", "תנא", "תקנתא", "אלא", "סיפא", "דינא", "קתני", "דקתני", "תקנתא", "אמר", "רבינא", "הכא", "בהוצי", "עסקינן", "לאפוקי", "מדאביי", "דאמר", "הוצא", "לית", "ליה", "תקנתא", "אלא", "בשטרא", "קמ\"ל", "דבחזית", "סגיא:"]

abbrev needsDocument (palmFence abayeView : Bool) : Bool := palmFence && abayeView

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 17).take 1 = ["רבינא"]) else
  if p = «abaye» then decide ((words.drop 22).take 1 = ["מדאביי"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 7 = ["דאמר", "הוצא", "לית", "ליה", "תקנתא", "אלא", "בשטרא"]) ∧
    (needsDocument true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 30).take 3 = ["קמ\"ל", "דבחזית", "סגיא:"]) ∧
    (needsDocument true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PalmFenceNeedsOnlyLooking
