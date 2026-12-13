import VerifiedTalmud.Catalog
/-! 16a:5. Positions in the reported study session. Lower indices are nearer the front. The final clause identifies Abraham in the reading of Genesis. -/
namespace Talmud.SeatingInStudy
open Catalog

def words : List String := ["יתיב", "רב", "אחוריה", "דרבי", "חייא", "ורבי", "חייא", "קמיה", "דרבי", "ויתיב", "רבי", "וקאמר", "מנין", "לשחיטה", "שהוא", "בתלוש", "שנאמר", "(בראשית", "כב,", "י)", "ויקח", "את", "המאכלת", "לשחוט", "א\"ל", "רב", "לרבי", "חייא", "מאי", "קאמר", "א\"ל", "וי\"ו", "דכתיב", "אאופתא", "קאמר", "והא", "קרא", "קאמר", "קרא", "זריזותיה", "דאברהם", "קמ\"ל"]

def seat (p : Person) : Nat :=
  if p = «rabi» then 0 else if p = «rabbi-chiyya» then 1 else if p = «rav» then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["יתיב", "רב"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 2 = ["דרבי", "חייא"]) else
  if p = «rabi» then decide ((words.drop 9).take 2 = ["ויתיב", "רבי"]) else
  if p = «abraham» then decide ((words.drop 40).take 1 = ["דאברהם"]) else
  false

theorem ordering  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["יתיב", "רב", "אחוריה", "דרבי", "חייא"] ∧
     (words.drop 5).take 4 = ["ורבי", "חייא", "קמיה", "דרבי"]) ∧
    (seat «rabi» < seat «rabbi-chiyya» ∧ seat «rabbi-chiyya» < seat «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem exchange  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 24).take 6 = ["א\"ל", "רב", "לרבי", "חייא", "מאי", "קאמר"] ∧
     (words.drop 38).take 4 = ["קרא", "זריזותיה", "דאברהם", "קמ\"ל"]) ∧
    (seat «rav» = seat «rabbi-chiyya» + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeatingInStudy
