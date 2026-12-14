import VerifiedTalmud.Catalog
/-! 16b:16. Record the two sons in the order of the cited verse. Rabbi Yoḥanan’s inference of repentance rests on the order. The model records only the order. -/
namespace Talmud.IsaacBeforeIshmael
open Catalog

def words : List String := ["והא", "ישמעאל", "דכתיב", "ביה", "גויעה", "ואסיפה", "אדהכי", "איתער", "בהו", "רבא", "אמר", "להו", "דרדקי", "הכי", "א\"ר", "יוחנן", "ישמעאל", "עשה", "תשובה", "בחיי", "אביו", "שנאמר", "(בראשית", "כה,", "ט)", "ויקברו", "אותו", "יצחק", "וישמעאל", "בניו"]

abbrev burialOrder : List Person := [«isaac», «ishmael»]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  if p = «ishmael» then decide ((words.drop 1).take 1 = ["ישמעאל"]) else
  if p = «isaac» then decide ((words.drop 27).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ishmael» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 25).take 5 = ["ויקברו", "אותו", "יצחק", "וישמעאל", "בניו"]) ∧
    (burialOrder.head? = some «isaac») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ishmael» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 16).take 5 = ["ישמעאל", "עשה", "תשובה", "בחיי", "אביו"]) ∧
    (burialOrder.length = 2 ∧ burialOrder.getLast? = some «ishmael») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsaacBeforeIshmael
