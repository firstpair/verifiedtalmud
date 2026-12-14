import VerifiedTalmud.Catalog
/-! 156a:1–2. Rav Ḥisda explains the change as adding little by little. The flags record a thick mixture and a changed method. Both conditions of the resolution are required. -/
namespace Talmud.StirringWithAChange
open Catalog

def paragraph1 : List String := ["רבי", "יוסי", "בר'", "יהודה", "היא", "והנ\"מ", "הוא", "דמשני", "היכי", "משני", "א\"ר", "חסדא", "על", "יד", "על", "יד"]
def paragraph2 : List String := ["ושוין", "שבוחשין", "את", "השתית", "בשבת", "ושותים", "זיתום", "המצרי", "והאמרת", "אין", "גובלין", "ל\"ק", "הא", "בעבה", "הא", "ברכה", "והני", "מילי", "הוא", "דמשני"]

def words : List String := paragraph1 ++ paragraph2
abbrev allowed (thick changed : Bool) := !thick && changed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 1).take 3 = ["יוסי", "בר'", "יהודה"]) else
  if p = «rav-chisda» then decide ((words.drop 11).take 1 = ["חסדא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 12).take 4 = ["על", "יד", "על", "יד"]) ∧
    (allowed t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t c : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 28).take 4 = ["הא", "בעבה", "הא", "ברכה"] ∧
     (words.drop 32).take 4 = ["והני", "מילי", "הוא", "דמשני"]) ∧
    (allowed t c = true ↔ t = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

end Talmud.StirringWithAChange
