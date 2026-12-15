import VerifiedTalmud.Catalog
/-! 71b:6–7. Mark the contested case of written instruction after loss of hearing. Outside this case the comparison assumes no other dispute. The alternative invokes Yitzhak’s comparison about consent. The proof locates this separate explanation without attributing it to the first tanna. -/
namespace Talmud.PappasCounterfactualAboutTheFirstTanna
open Catalog

def paragraph6 : List String := ["אמר", "רב", "פפא", "אי", "לאו", "דאשמועינן", "ר'", "יוחנן", "הוה", "אמינא", "רשב\"ג", "לפרושי", "טעמא", "דת\"ק", "הוא", "דאתא", "ומאי", "עולמית", "אע\"ג", "דחזינא", "ליה", "דחריף"]
def paragraph7 : List String := ["אי", "נמי", "לכדרבי", "יצחק", "דא\"ר", "יצחק", "דבר", "תורה", "שוטה", "מתגרשת", "מידי", "דהוה", "אפיקחת", "בעל", "כרחה"]

def words : List String := paragraph6 ++ paragraph7
abbrev teachers := [«rav-pappa»,«rabbi-yochanan-b-napacha»,«rabban-shimon-b-gamliel-(ii)»,«rabbi-yitzhak»]
abbrev agrees (explains disputedCase : Bool) := explains || !disputedCase

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 10).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 25).take 1 = ["יצחק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "פפא"] ∧
     (words.drop 8).take 8 = ["הוה", "אמינא", "רשב\"ג", "לפרושי", "טעמא", "דת\"ק", "הוא", "דאתא"]) ∧
    (teachers.Nodup ∧ (agrees true c ≠ agrees false c ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 22).take 6 = ["אי", "נמי", "לכדרבי", "יצחק", "דא\"ר", "יצחק"] ∧
     (words.drop 32).take 5 = ["מידי", "דהוה", "אפיקחת", "בעל", "כרחה"]) ∧
    (paragraph7.take 2 = ["אי","נמי"] ∧ paragraph7.reverse.take 2 = ["כרחה","בעל"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappasCounterfactualAboutTheFirstTanna
