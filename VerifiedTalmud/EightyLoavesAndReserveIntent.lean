import VerifiedTalmud.Catalog
/-! 50a:13–15. Follow Rabbi Zeira’s two explicit cases. The offering can consecrate forty and cannot fulfill a condition requiring all eighty. Use the reserve interpretation for Hizkiya and the reported zero outcome for Rabbi Yohanan in the unstipulated case. -/
namespace Talmud.EightyLoavesAndReserveIntent
open Catalog

def paragraph13 : List String := ["והרי", "תודה", "דליתה", "בטעות", "וליתה", "בזה", "אחר", "זה", "ואיתמר", "תודה", "שנשחטה", "על", "שמונים", "חלות", "חזקיה", "אמר", "קדשו", "עלה", "מ'", "מתוך", "שמונים", "ר'", "יוחנן", "אמר", "לא", "קדשו", "עלה", "מ'", "מתוך", "שמונים"]
def paragraph14 : List String := ["הא", "איתמר", "עלה", "אמר", "ר'", "(זירא)", "הכל", "מודים", "היכא", "דאמר", "ליקדשו", "ארבעים", "מתוך", "שמונים", "דקדשי", "לא", "יקדשו", "ארבעים", "אלא", "אם", "כן", "קדשו", "שמונים", "כולי", "עלמא", "לא", "פליגי", "דלא", "קדשו"]
def paragraph15 : List String := ["כי", "פליגי", "בסתמא", "מר", "סבר", "לאחריות", "קא", "מכוין", "ועל", "תנאי", "אייתינהו"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
inductive Instruction where | forty | allOrNone | silent deriving DecidableEq
open Instruction
abbrev countLoaves (reserve : Bool) (i : Instruction) : Nat := if i = forty || (i = silent && reserve) then 40 else 0

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 14).take 1 = ["חזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["ר'", "יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 34).take 2 = ["ר'", "(זירא)"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 36).take 9 = ["הכל", "מודים", "היכא", "דאמר", "ליקדשו", "ארבעים", "מתוך", "שמונים", "דקדשי"] ∧
     (words.drop 45).take 14 = ["לא", "יקדשו", "ארבעים", "אלא", "אם", "כן", "קדשו", "שמונים", "כולי", "עלמא", "לא", "פליגי", "דלא", "קדשו"]) ∧
    (countLoaves r forty = 40 ∧ countLoaves r allOrNone = 0) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i : Instruction) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 14).take 7 = ["חזקיה", "אמר", "קדשו", "עלה", "מ'", "מתוך", "שמונים"] ∧
     (words.drop 21).take 9 = ["ר'", "יוחנן", "אמר", "לא", "קדשו", "עלה", "מ'", "מתוך", "שמונים"] ∧
     (words.drop 59).take 3 = ["כי", "פליגי", "בסתמא"]) ∧
    (countLoaves true i ≠ countLoaves false i ↔ i = silent) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.EightyLoavesAndReserveIntent
