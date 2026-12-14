import VerifiedTalmud.Catalog
/-! 104a:9–11. The flags record an offering she owes and the clause of responsibility written for her. The second flag marks a marriage already effective before the woman was taken. The clause delays it until the wedding canopy. -/
namespace Talmud.LayFormulaExpounded
open Catalog

def paragraph9 : List String := ["רבי", "יהודה", "היה", "דורש", "לשון", "הדיוט", "דתניא", "ר'", "יהודה", "אומר", "אדם", "מביא", "קרבן", "עשיר", "על", "אשתו", "וכן", "כל", "קרבן", "וקרבן", "שהיא", "חייבת", "שכך", "כותב", "לה", "אחריות", "דאית", "ליך", "עלי", "מן", "קדמת", "דנא"]
def paragraph10 : List String := ["הלל", "הזקן", "היה", "דורש", "לשון", "הדיוט", "דתניא", "אנשי", "אלכסנדריא", "היו", "מקדשין", "את", "נשותיהם", "ובשעת", "כניסתן", "לחופה", "באין", "אחרים", "וחוטפים", "אותם", "מהן", "ובקשו", "חכמים", "לעשות", "בניהם", "ממזרים"]
def paragraph11 : List String := ["אמר", "להן", "הלל", "הזקן", "הביאו", "לי", "כתובת", "אמכם", "הביאו", "לו", "כתובת", "אמן", "ומצא", "שכתוב", "בהן", "לכשתכנסי", "לחופה", "הוי", "לי", "לאינתו", "ולא", "עשו", "בניהם", "ממזרים"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev husbandPays (owed clause : Bool) := owed && clause
abbrev mamzer (seized afterCanopy : Bool) := seized && afterCanopy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «hillel» then decide ((words.drop 32).take 2 = ["הלל", "הזקן"]) else
  false

theorem textualCase (o c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 22).take 10 = ["שכך", "כותב", "לה", "אחריות", "דאית", "ליך", "עלי", "מן", "קדמת", "דנא"]) ∧
    (husbandPays o c = true ↔ o = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 73).take 5 = ["לכשתכנסי", "לחופה", "הוי", "לי", "לאינתו"] ∧
     (words.drop 78).take 4 = ["ולא", "עשו", "בניהם", "ממזרים"]) ∧
    (mamzer true c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LayFormulaExpounded
