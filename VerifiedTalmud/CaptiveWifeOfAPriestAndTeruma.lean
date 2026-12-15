import VerifiedTalmud.Catalog
/-! 81a:11–12. The first flag marks the strict earlier generations, Beit Shammai, for whom the writing of a bill of divorce already forbids a priest’s wife; the later generation is Rabbi Dosa, who lets a captive wife eat teruma. The flags mark intercourse and fondling. Fondling by her captor does not disqualify her from the priesthood; only intercourse would. Rabbi Dosa is taken as the catalog’s plain Rabbi Dosa; the ruling is cited from Eduyot 3:6. -/
namespace Talmud.CaptiveWifeOfAPriestAndTeruma
open Catalog

def paragraph11 : List String := ["דורות", "הראשונים", "ב\"ש", "דורות", "האחרונים", "רבי", "דוסא", "דתניא", "שבוייה", "אוכלת", "בתרומה", "דברי", "ר'", "דוסא"]
def paragraph12 : List String := ["א\"ר", "דוסא", "וכי", "מה", "עשה", "לה", "ערבי", "זה", "מפני", "שמיעך", "לה", "בין", "דדיה", "פסלה", "מן", "הכהונה"]

def words : List String := paragraph11 ++ paragraph12
abbrev forbiddenAfterWriting (strictGeneration written : Bool) : Bool := strictGeneration && written
abbrev disqualified (intercourse : Bool) : Bool := intercourse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 12).take 2 = ["ר'", "דוסא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 0).take 7 = ["דורות", "הראשונים", "ב\"ש", "דורות", "האחרונים", "רבי", "דוסא"]) ∧
    (forbiddenAfterWriting true w = w ∧ forbiddenAfterWriting false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 16).take 14 = ["וכי", "מה", "עשה", "לה", "ערבי", "זה", "מפני", "שמיעך", "לה", "בין", "דדיה", "פסלה", "מן", "הכהונה"]) ∧
    (disqualified false = false ∧ disqualified true = true ∧ forbiddenAfterWriting false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CaptiveWifeOfAPriestAndTeruma
