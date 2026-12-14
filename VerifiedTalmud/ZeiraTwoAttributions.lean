import VerifiedTalmud.Catalog
/-! 54b:8. A true flag marks the report from the house of Rav in Babylonia, a false flag the attribution to one authority that he heard later. Compare reports by place alone. The model does not decide between them. -/
namespace Talmud.ZeiraTwoAttributions
open Catalog

def words : List String := ["ואמר", "רבי", "זירא", "כי", "הוינן", "בי", "רב", "בבבל", "הוה", "אמרי", "הא", "דתניא", "יום", "הכפורים", "שחל", "להיות", "ערב", "שבת", "לא", "היו", "תוקעין", "ובמוצאי", "שבת", "לא", "היו", "מבדילין", "דברי", "הכל", "היא", "כי", "סליקית", "להתם", "אשכחתיה", "לרבי", "יהודה", "בריה", "דר'", "שמעון", "בן", "פזי", "דיתיב", "וקאמר", "ר\"ע", "היא"]

abbrev unanimous (inBabylonia : Bool) := inBabylonia

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 34).take 6 = ["יהודה", "בריה", "דר'", "שמעון", "בן", "פזי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 26).take 3 = ["דברי", "הכל", "היא"]) ∧
    (unanimous true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 29).take 4 = ["כי", "סליקית", "להתם", "אשכחתיה"]) ∧
    (unanimous a ≠ unanimous b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ZeiraTwoAttributions
