import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13b:6–8. The flags mark grapes cut for the press and Rav Menashya bar Gadda’s version. In Rabbi Abba’s version only the grapes lack handles. In his version even grain cut for roofing has no handles, and grapes all the more, since the harvester does not want the stems. -/
namespace Talmud.StemsAndStrawNoHandles
open Catalog

def paragraph6 : List String := ["ואמר", "רבי", "אבא", "אמר", "רב", "הונא", "הבוצר", "לגת", "אין", "לו", "ידות"]
def paragraph7 : List String := ["ורב", "מנשיא", "בר", "גדא", "אמר", "רב", "הונא", "הקוצר", "לסכך", "אין", "לו", "ידות"]
def paragraph8 : List String := ["מאן", "דאמר", "קוצר", "כל", "שכן", "בוצר", "דלא", "ניחא", "ליה", "דלא", "נימצייה", "לחמריה", "מאן", "דאמר", "בוצר", "שאין", "לו", "ידות", "אבל", "קוצר", "יש", "לו", "ידות", "דניחא", "ליה", "דליסכך", "בהו", "כי", "היכי", "דלא", "ליבדרן"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev noHandles (grapes menashyaView : Bool) := grapes || menashyaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 3 = ["ואמר", "רבי", "אבא"]) else
  if p = «rav-huna» then decide ((words.drop 3).take 4 = ["אמר", "רב", "הונא", "הבוצר"]) else
  if p = «rav-menashya-b-gada» then decide ((words.drop 11).take 4 = ["ורב", "מנשיא", "בר", "גדא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-menashya-b-gada» = true ∧
     (words.drop 6).take 5 = ["הבוצר", "לגת", "אין", "לו", "ידות"]) ∧
    (noHandles true m = true ∧ noHandles false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-menashya-b-gada» = true ∧
     (words.drop 18).take 5 = ["הקוצר", "לסכך", "אין", "לו", "ידות"]) ∧
    (noHandles g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.StemsAndStrawNoHandles
