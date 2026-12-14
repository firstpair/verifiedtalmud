import VerifiedTalmud.Catalog
/-! 20a:4–6. The first flag selects Rabbi Yehuda’s view, the second marks a text that must be written in a beautiful manner. Only for the Rabbis and only where beauty is required, as with the divine name in a scroll. A bill of divorce has no such requirement. -/
namespace Talmud.PenPassedOverTheWriting
open Catalog

def paragraph4 : List String := ["אמר", "רב", "חסדא", "גט", "שכתבו", "שלא", "לשמה", "והעביר", "עליו", "קולמוס", "לשמה", "באנו", "למחלוקת", "רבי", "יהודה", "ורבנן"]
def paragraph5 : List String := ["דתניא", "הרי", "שהיה", "צריך", "לכתוב", "את", "השם", "ונתכוין", "לכתוב", "יהודה", "וטעה", "ולא", "הטיל", "בו", "דלת", "מעביר", "עליו", "קולמוס", "ומקדשו", "דברי", "רבי", "יהודה", "וחכמים", "אומרים", "אין", "השם", "מן", "המובחר"]
def paragraph6 : List String := ["אמר", "רב", "אחא", "בר", "יעקב", "דילמא", "לא", "היא", "עד", "כאן", "לא", "קאמרי", "רבנן", "התם", "דבעינא", "(שמות", "טו,", "ב)", "זה", "אלי", "ואנוהו", "וליכא", "אבל", "הכא", "לא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev valid (yehudaView beautyRequired : Bool) := yehudaView || !beautyRequired

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 4 = ["אמר", "רב", "חסדא", "גט"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 35).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 46).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 31).take 7 = ["מעביר", "עליו", "קולמוס", "ומקדשו", "דברי", "רבי", "יהודה"]) ∧
    (valid true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (y b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 52).take 6 = ["עד", "כאן", "לא", "קאמרי", "רבנן", "התם"] ∧
     (words.drop 66).take 3 = ["אבל", "הכא", "לא"]) ∧
    (valid y b = false ↔ y = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases b <;> decide

end Talmud.PenPassedOverTheWriting
