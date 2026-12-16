import VerifiedTalmud.Catalog
/-! 60b:15. Index the reported associations from zero. This describes a historical list without asserting any medical relationship. Eight descriptions have their conclusions on this page. Meat and wine form a single ninth entry completed on 61a. -/
namespace Talmud.TheUnfinishedNinthEntry
open Catalog

def words : List String := ["דמשמשא", "בי", "ריחיא", "הוו", "לה", "בני", "נכפי", "דמשמשא", "על", "ארעא", "הוו", "לה", "בני", "שמוטי", "דדרכא", "על", "רמא", "דחמרא", "הוו", "לה", "בני", "גירדני", "דאכלה", "חרדלא", "הוו", "לה", "בני", "זלזלני", "דאכלה", "תחלי", "הוו", "לה", "בני", "דולפני", "דאכלה", "מוניני", "הוו", "לה", "בני", "מציצי", "עינא", "דאכלה", "גרגושתא", "הוו", "לה", "בני", "מכוערי", "דשתיא", "שיכרא", "הוו", "לה", "בני", "אוכמי", "דאכלה", "בישרא", "ושתיא", "חמרא", "הוו", "לה", "בני"]

abbrev entries655 := ["mill","ground","donkey","mustard","cress","brine","soil","liquor","meat and wine"]
abbrev complete655 (n : Nat) := n < 8

theorem textualCase  :
    ((words.drop 22).take 6 = ["דאכלה", "חרדלא", "הוו", "לה", "בני", "זלזלני"] ∧
     (words.drop 28).take 6 = ["דאכלה", "תחלי", "הוו", "לה", "בני", "דולפני"]) ∧
    (entries655[3]? = some "mustard" ∧ entries655[4]? = some "cress") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 47).take 6 = ["דשתיא", "שיכרא", "הוו", "לה", "בני", "אוכמי"] ∧
     (words.drop 53).take 7 = ["דאכלה", "בישרא", "ושתיא", "חמרא", "הוו", "לה", "בני"]) ∧
    (entries655.length = 9 ∧ complete655 7 ∧ ¬ complete655 8 ∧ entries655[8]? = some "meat and wine") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheUnfinishedNinthEntry
