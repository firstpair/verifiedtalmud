import VerifiedTalmud.Catalog
/-! 35a:5–7. A true flag selects Rabbi Yose and a false flag Rabbi Yehuda. The count is in months, written as a numeral letter in the text. The flag is reliance on her having turned over to avoid pregnancy. The other view is concerned that she did not do so properly. -/
namespace Talmud.WaitingAfterForcedRelations
open Catalog

def paragraph5 : List String := ["א\"ל", "אביי", "בשלמא", "גיורת", "כיון", "דדעתה", "לאיגיורי", "מנטרה", "נפשה", "כדי", "להבחין", "בין", "זרע", "שנזרע", "בקדושה", "ובין", "זרע", "שנזרע", "שלא", "בקדושה", "שבויה", "ושפחה", "נמי", "דשמעי", "ממרייהו", "ומנטרי", "נפשייהו", "אלא", "יוצאת", "בשן", "ועין", "היכי", "משכחת", "לה"]
def paragraph6 : List String := ["וכי", "תימא", "כל", "דממילא", "מודה", "ר'", "יוסי", "והתנן", "אנוסה", "ומפותה", "צריכה", "להמתין", "ג'", "חדשים", "דברי", "ר'", "יהודה", "רבי", "יוסי", "מתיר", "ליארס", "ולינשא", "מיד"]
def paragraph7 : List String := ["אלא", "אמר", "אביי", "אשה", "מזנה", "מתהפכת", "שלא", "תתעבר", "ואידך", "חיישינן", "שמא", "לא", "נתהפכה", "יפה", "יפה:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev waits (yose : Bool) : Nat := if yose then 0 else 3
abbrev concern (trustsTurning : Bool) := !trustsTurning

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 40).take 1 = ["יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 50).take 1 = ["יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 4 = ["אנוסה", "ומפותה", "צריכה", "להמתין"] ∧
     (words.drop 51).take 6 = ["רבי", "יוסי", "מתיר", "ליארס", "ולינשא", "מיד"]) ∧
    (waits y = 0 ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 60).take 5 = ["אשה", "מזנה", "מתהפכת", "שלא", "תתעבר"] ∧
     (words.drop 66).take 5 = ["חיישינן", "שמא", "לא", "נתהפכה", "יפה"]) ∧
    (concern t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WaitingAfterForcedRelations
