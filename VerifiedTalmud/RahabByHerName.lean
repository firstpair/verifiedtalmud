import VerifiedTalmud.Catalog
/-! 15a:8. Means 0 by name, 1 by voice, 2 by memory, 3 by sight: Rahab by her name, Yael by her voice, Abigail by being remembered, Michal daughter of Saul by her appearance. Rabbi Yitzḥak: whoever says “Rahab, Rahab” is immediately affected. Rav Naḥman said it without effect; Rabbi Yitzḥak answered that he meant one who knew her. The first flag marks knowing her, the second saying the name twice. -/
namespace Talmud.RahabByHerName
open Catalog

def words : List String := ["תנו", "רבנן", "רחב", "בשמה", "זינתה", "יעל", "בקולה", "אביגיל", "בזכירתה", "מיכל", "בת", "שאול", "בראייתה", "אמר", "רבי", "יצחק", "כל", "האומר", "רחב", "רחב", "מיד", "ניקרי", "א\"ל", "רב", "נחמן", "אנא", "אמינא", "רחב", "רחב", "ולא", "איכפת", "לי", "אמר", "ליה", "כי", "קאמינא", "ביודעה", "ובמכירה"]

abbrev means (p : Person) : Nat := if p = «rahab» then 0 else if p = «yael» then 1 else if p = «abigail» then 2 else if p = «mikhal» then 3 else 4
abbrev affected (knewHer saysTwice : Bool) : Bool := knewHer && saysTwice

def inPassage (p : Person) : Bool :=
  if p = «rahab» then decide ((words.drop 2).take 2 = ["רחב", "בשמה"]) else
  if p = «yael» then decide ((words.drop 5).take 2 = ["יעל", "בקולה"]) else
  if p = «abigail» then decide ((words.drop 7).take 2 = ["אביגיל", "בזכירתה"]) else
  if p = «mikhal» then decide ((words.drop 9).take 3 = ["מיכל", "בת", "שאול"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 13).take 3 = ["אמר", "רבי", "יצחק"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 23).take 3 = ["רב", "נחמן", "אנא"]) else
  false

theorem textualCase  :
    (inPassage «rahab» = true ∧
     inPassage «yael» = true ∧
     inPassage «abigail» = true ∧
     inPassage «mikhal» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 11 = ["רחב", "בשמה", "זינתה", "יעל", "בקולה", "אביגיל", "בזכירתה", "מיכל", "בת", "שאול", "בראייתה"]) ∧
    (means «rahab» = 0 ∧ means «yael» = 1 ∧ means «abigail» = 2 ∧ means «mikhal» = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rahab» = true ∧
     inPassage «yael» = true ∧
     inPassage «abigail» = true ∧
     inPassage «mikhal» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 34).take 4 = ["כי", "קאמינא", "ביודעה", "ובמכירה"]) ∧
    (affected true true = true ∧ affected false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RahabByHerName
