import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 64b:2–3. Count red wine, dark wine, much wine and little wine. A true flag marks abundant blood; the teaching links it to many children. -/
namespace Talmud.VinesAndBlood
open Catalog

def paragraph2 : List String := ["מתני׳", "נשים", "בבתוליהם", "כגפנים", "יש", "גפן", "שיינה", "אדום", "ויש", "גפן", "שיינה", "שחור", "ויש", "גפן", "שיינה", "מרובה", "ויש", "גפן", "שיינה", "מועט", "ר'", "יהודה", "אומר", "כל", "גפן", "יש", "בה", "יין", "ושאין", "בה", "יין", "ה\"ז", "דורקטי"]
def paragraph3 : List String := ["גמ׳", "תנא", "דור", "קטוע", "תני", "רבי", "חייא", "כשם", "שהשאור", "יפה", "לעיסה", "כך", "דמים", "יפין", "לאשה", "תנא", "משום", "ר\"מ", "כל", "אשה", "שדמיה", "מרובין", "בניה", "מרובין"]

def words : List String := paragraph2 ++ paragraph3
abbrev manyChildren (muchBlood : Bool) := muchBlood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["יהודה", "אומר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 38).take 2 = ["רבי", "חייא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((paragraph3.drop 17).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (r d m l : Nat) :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 4).take 8 = ["יש", "גפן", "שיינה", "אדום", "ויש", "גפן", "שיינה", "שחור"]) ∧
    (r = 1 → d = 1 → m = 1 → l = 1 → r + d + m + l = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 40).take 8 = ["כשם", "שהשאור", "יפה", "לעיסה", "כך", "דמים", "יפין", "לאשה"]) ∧
    (manyChildren b = true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.VinesAndBlood
