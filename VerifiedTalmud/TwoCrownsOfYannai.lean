import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66a:10–11. The flags record holding the kingship and the high priesthood. He speaks to Yannai as holder of both offices. -/
namespace Talmud.TwoCrownsOfYannai
open Catalog

def paragraph10 : List String := ["היה", "שם", "זקן", "אחד", "ויהודה", "בן", "גדידיה", "שמו", "ויאמר", "יהודה", "בן", "גדידיה", "לינאי", "המלך", "ינאי", "המלך", "רב", "לך", "כתר", "מלכות", "הנח", "כתר", "כהונה", "לזרעו", "של", "אהרן", "שהיו", "אומרים", "אמו", "נשבית", "במודיעים", "ויבוקש", "הדבר", "ולא", "נמצא", "ויבדלו", "חכמי", "ישראל", "בזעם"]
def paragraph11 : List String := ["ויאמר", "אלעזר", "בן", "פועירה", "לינאי", "המלך", "ינאי", "המלך", "הדיוט", "שבישראל", "כך", "הוא", "דינו", "ואתה", "מלך", "וכהן", "גדול", "כך", "הוא", "דינך", "ומה", "אעשה", "אם", "אתה", "שומע", "לעצתי", "רומסם", "ותורה", "מה", "תהא", "עליה", "הרי", "כרוכה", "ומונחת", "בקרן", "זוית", "כל", "הרוצה", "ללמוד", "יבוא", "וילמוד"]

def words : List String := paragraph10 ++ paragraph11
abbrev crowns (king priest : Bool) : Nat := king.toNat + priest.toNat

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-gedidya» then decide ((words.drop 9).take 3 = ["יהודה", "בן", "גדידיה"]) else
  if p = «yannai» then decide ((words.drop 12).take 2 = ["לינאי", "המלך"]) else
  if p = «eleazar-b-pahora» then decide ((words.drop 40).take 3 = ["אלעזר", "בן", "פועירה"]) else
  if p = «aaron» then decide ((words.drop 25).take 1 = ["אהרן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «yehudah-b-gedidya» = true ∧
     inPassage «yannai» = true ∧
     inPassage «eleazar-b-pahora» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 16).take 10 = ["רב", "לך", "כתר", "מלכות", "הנח", "כתר", "כהונה", "לזרעו", "של", "אהרן"]) ∧
    (crowns true p = 1 ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (k p : Bool) :
    (inPassage «yehudah-b-gedidya» = true ∧
     inPassage «yannai» = true ∧
     inPassage «eleazar-b-pahora» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 52).take 7 = ["ואתה", "מלך", "וכהן", "גדול", "כך", "הוא", "דינך"]) ∧
    (crowns k p = 2 ↔ k = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases p <;> decide

end Talmud.TwoCrownsOfYannai
