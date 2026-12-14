import VerifiedTalmud.Catalog
/-! 13b:5–6. The second flag records that the verse includes her. The objection is attributed to Ravina or to Rav Sherevya. A true flag marks eating of the offerings. Sacrificing is permitted. -/
namespace Talmud.BetrothedYevamaAndMourningPriest
open Catalog

def paragraph5 : List String := ["מתקיף", "לה", "רבינא", "ואיתימא", "רב", "שרביה", "אלא", "מעתה", "ארוסה", "לא", "תתייבם", "החוצה", "לרבות", "את", "הארוסה"]
def paragraph6 : List String := ["תנו", "רבנן", "כהן", "גדול", "מקריב", "אונן", "ואינו", "אוכל", "רבי", "יהודה", "אומר", "כל", "היום", "מאי", "כל", "היום", "אמר", "רבא", "לא", "נצרכה", "אלא", "להביאו", "מתוך", "ביתו"]

def words : List String := paragraph5 ++ paragraph6
abbrev yibbum (betrothed included : Bool) := !betrothed || included
abbrev allowed (eats : Bool) := !eats

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 4 = ["רבי", "יהודה", "אומר", "כל"]) else
  if p = «rava» then decide ((words.drop 31).take 3 = ["אמר", "רבא", "לא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["אלא", "מעתה", "ארוסה", "לא", "תתייבם"]) ∧
    (yibbum true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 6 = ["כהן", "גדול", "מקריב", "אונן", "ואינו", "אוכל"]) ∧
    (allowed e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BetrothedYevamaAndMourningPriest
