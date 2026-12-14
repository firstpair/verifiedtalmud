import VerifiedTalmud.Catalog
/-! 20a:26. Record the practitioner and the one who cursed in the order the paragraph gives them. Whether the curse targets the person or the practice is left open. Only the practice of crumbling a clod draws a curse here. -/
namespace Talmud.ClodExaminationCurse
open Catalog

def words : List String := ["כי", "אתו", "לקמיה", "דרבה", "בר", "אבוה", "אמר", "להו", "במקומה", "שנינו", "רבי", "חנינא", "פלי", "קורטא", "דגרגשתא", "ובדיק", "ביה", "לייט", "עליה", "רבי", "ישמעאל", "ברבי", "יוסי", "באסכרה"]

abbrev critic (p : Person) : Option Person := if p = «rabbi-chanina-b-chama» then some «rabbi-yishmael-b-yose» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 3).take 3 = ["דרבה", "בר", "אבוה"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 11).take 1 = ["חנינא"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 20).take 3 = ["ישמעאל", "ברבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 17).take 7 = ["לייט", "עליה", "רבי", "ישמעאל", "ברבי", "יוסי", "באסכרה"]) ∧
    (critic «rabbi-chanina-b-chama» = some «rabbi-yishmael-b-yose») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 8).take 2 = ["במקומה", "שנינו"]) ∧
    (critic «rabbah-b-avuha» = none ∧ critic «rabbi-yishmael-b-yose» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClodExaminationCurse
