import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 7a:10–11. A true flag marks a matter of Torah law. Both rules concern two authorities of equal standing. Rav Yosef rules in accordance with Rabbi Yehoshua ben Korḥa. A true flag marks a public act. The first version concerns the repentance and the second the original conduct. The comparison treats the flag alone. -/
namespace Talmud.KorhaStringentLenient
open Catalog

def paragraph10 : List String := ["היו", "שנים", "אחד", "מטמא", "ואחד", "מטהר", "אחד", "אוסר", "ואחד", "מתיר", "אם", "היה", "אחד", "מהם", "גדול", "מחבירו", "בחכמה", "ובמנין", "הלך", "אחריו", "ואם", "לאו", "הלך", "אחר", "המחמיר", "ר'", "יהושע", "בן", "קרחה", "אומר", "בשל", "תורה", "הלך", "אחר", "המחמיר", "בשל", "סופרים", "הלך", "אחר", "המיקל", "א\"ר", "יוסף", "הלכתא", "כרבי", "יהושע", "בן", "קרחה"]
def paragraph11 : List String := ["ת\"ר", "וכולן", "שחזרו", "בהן", "אין", "מקבלין", "אותן", "עולמית", "דברי", "ר\"מ", "ר\"י", "אומר", "חזרו", "בהן", "במטמוניות", "אין", "מקבלין", "אותן", "בפרהסיא", "מקבלין", "אותן", "א\"ד", "עשו", "דבריהם", "במטמוניות", "מקבלין", "אותן"]

def words : List String := paragraph10 ++ paragraph11
abbrev firstView (_torah : Bool) := true
abbrev korhaStrict (torah : Bool) := torah
abbrev accepted (publicly : Bool) := publicly
abbrev alternate (publicly : Bool) := !publicly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 26).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 41).take 1 = ["יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((paragraph11.drop 9).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((paragraph11.drop 10).take 1 = ["ר\"י"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 20).take 5 = ["ואם", "לאו", "הלך", "אחר", "המחמיר"] ∧
     (words.drop 35).take 5 = ["בשל", "סופרים", "הלך", "אחר", "המיקל"]) ∧
    (firstView t ≠ korhaStrict t ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p : Bool) :
    (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 59).take 9 = ["חזרו", "בהן", "במטמוניות", "אין", "מקבלין", "אותן", "בפרהסיא", "מקבלין", "אותן"] ∧
     (words.drop 69).take 5 = ["עשו", "דבריהם", "במטמוניות", "מקבלין", "אותן"]) ∧
    (accepted p ≠ alternate p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.KorhaStringentLenient
