import VerifiedTalmud.Catalog
/-! 50b:1. Neither: “drawing” follows “you shall draw water with joy”, and “important” follows Rav Naḥman’s saying that it is an important mitzva from the six days of creation. Rav Eina, who disputes with Rav Yehuda, has two catalog entries and is not named. Rav Naḥman: it is an important mitzva coming from the six days of creation; the second flag marks that reading. -/
namespace Talmud.DrawingOrImportantCelebration
open Catalog

def words : List String := ["גמ׳", "איתמר", "רב", "יהודה", "ורב", "עינא", "חד", "תני", "שואבה", "וחד", "תני", "חשובה", "אמר", "מר", "זוטרא", "מאן", "דתני", "שואבה", "לא", "משתבש", "ומאן", "דתני", "חשובה", "לא", "משתבש", "מאן", "דתני", "שואבה", "לא", "משתבש", "דכתיב", "(ישעיהו", "יב,", "ג)", "ושאבתם", "מים", "בששון", "ומאן", "דתני", "חשובה", "לא", "משתבש", "דאמר", "רב", "נחמן", "מצוה", "חשובה", "היא", "ובאה", "מששת", "ימי", "בראשית"]

abbrev notMistaken (shoeva hashuva : Bool) := shoeva || hashuva

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 3 = ["רב", "יהודה", "ורב"]) else
  if p = «mar-zutra» then decide ((words.drop 12).take 3 = ["אמר", "מר", "זוטרא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 42).take 3 = ["דאמר", "רב", "נחמן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 15).take 5 = ["מאן", "דתני", "שואבה", "לא", "משתבש"]) ∧
    (notMistaken true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 45).take 7 = ["מצוה", "חשובה", "היא", "ובאה", "מששת", "ימי", "בראשית"]) ∧
    (notMistaken s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DrawingOrImportantCelebration
