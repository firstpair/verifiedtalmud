import VerifiedTalmud.Catalog
/-! 36b:3. The two modes of consumption in the reply. Leave the actual quantity swallowed in the unusual mode free. -/
namespace Talmud.KutahTwoModes
open Catalog

def words : List String := ["א\"ל", "הנח", "לכותח", "הבבלי", "דליכא", "כזית", "בכדי", "אכילת", "פרס", "אי", "דקא", "שריף", "ליה", "מישרף", "בטלה", "דעתו", "אצל", "כל", "אדם", "אי", "מישטר", "קא", "שטר", "לא", "משכחת", "כזית", "בכדי", "אכילת", "פרס"]

def normal (swallow : Bool) := !swallow
def reaches (swallow quantity : Bool) := swallow && quantity

theorem noCombination (s q : Bool) :
    ((words.drop 9).take 10 = ["אי", "דקא", "שריף", "ליה", "מישרף", "בטלה", "דעתו", "אצל", "כל", "אדם"] ∧
     (words.drop 19).take 10 = ["אי", "מישטר", "קא", "שטר", "לא", "משכחת", "כזית", "בכדי", "אכילת", "פרס"]) ∧
    (¬ (normal s = true ∧ reaches s q = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases q <;> decide

theorem quantityAlone (q : Bool) :
    ((words.drop 14).take 5 = ["בטלה", "דעתו", "אצל", "כל", "אדם"]) ∧
    (reaches true q = true → normal true = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.KutahTwoModes
