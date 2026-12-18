import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 54a:11–13. The flags record a tie to the tail and a tie to the hump. The numbers count bound forelegs and hind legs. One of each, as with Isaac, or both pairs. -/
namespace Talmud.CamelBoundLikeIsaac
open Catalog

def paragraph11 : List String := ["גמ׳", "תנא", "לא", "יצא", "הגמל", "במטולטלת", "הקשורה", "לו", "בזנבו", "אבל", "יוצא", "הוא", "במטולטלת", "הקשורה", "בזנבו", "ובחוטרתו", "אמר", "רבה", "בר", "רב", "הונא", "יוצא", "הגמל", "במטולטלת", "הקשורה", "לה", "בשילייתה:"]
def paragraph12 : List String := ["לא", "עקוד", "ולא", "רגול:", "א\"ר", "יהודה", "עקוד", "עקידת", "יד", "ורגל", "כיצחק", "בן", "אברהם", "רגול", "שלא", "יכוף", "ידו", "על", "גבי", "זרועו", "ויקשור"]
def paragraph13 : List String := ["מיתיבי", "עקוד", "שתי", "ידים", "ושתי", "רגלים", "רגול", "שלא", "יכוף", "ידו", "על", "גבי", "זרועו", "ויקשור", "הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "עקוד", "עקידת", "יד", "ורגל", "או", "שתי", "ידים", "ושתי", "רגלים", "רגול", "שלא", "יכוף", "ידו", "ע\"ג", "זרועו", "ויקשור"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev mayGoOut (tiedToTail tiedToHump : Bool) := !tiedToTail || tiedToHump
abbrev akud (forelegs hindlegs : Nat) := (forelegs == 1 && hindlegs == 1) || (forelegs == 2 && hindlegs == 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 16).take 5 = ["אמר", "רבה", "בר", "רב", "הונא"]) else
  if p = «isaac» then decide ((words.drop 37).take 3 = ["כיצחק", "בן", "אברהם"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((paragraph12.drop 5).take 1 = ["יהודה"]) else
  if p = «abraham» then decide ((paragraph12.drop 12).take 1 = ["אברהם"]) else
  false

theorem textualCase (h : Bool) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «abraham» = true) ∧
    ((inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 9).take 7 = ["אבל", "יוצא", "הוא", "במטולטלת", "הקשורה", "בזנבו", "ובחוטרתו"]) ∧
    (mayGoOut true h = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «abraham» = true) ∧
    ((inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 68).take 9 = ["עקוד", "עקידת", "יד", "ורגל", "או", "שתי", "ידים", "ושתי", "רגלים"]) ∧
    (akud 1 1 = true ∧ akud 2 2 = true ∧ akud 2 0 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CamelBoundLikeIsaac
