import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 103a:25–28. Rebbi addresses his sons about honoring their stepmother and names Yosef Hefni and Shimon Efrati as the attendants who served him in life. The first entry is the duty derived through the father during his life. The second also records his personal request for continued honor. -/
namespace Talmud.RebbisHouseholdAndTheLimitOfTheCommand
open Catalog

def paragraph25 : List String := ["ת\"ר", "בשעת", "פטירתו", "של", "רבי", "אמר", "לבני", "אני", "צריך", "נכנסו", "בניו", "אצלו", "אמר", "להם", "הזהרו", "בכבוד", "אמכם", "נר", "יהא", "דלוק", "במקומו", "שולחן", "יהא", "ערוך", "במקומו", "מטה", "תהא", "מוצעת", "במקומה", "יוסף", "חפני", "שמעון", "אפרתי", "הם", "שמשוני", "בחיי", "והם", "ישמשוני", "במותי:"]
def paragraph26 : List String := ["הזהרו", "בכבוד", "אמכם:", "דאורייתא", "היא", "דכתיב", "(שמות", "כ,", "יא)", "כבד", "את", "אביך", "ואת", "אמך", "אשת", "אב", "הואי"]
def paragraph27 : List String := ["אשת", "אב", "נמי", "דאורייתא", "היא", "דתניא", "כבד", "את", "אביך", "ואת", "אמך", "את", "אביך", "זו", "אשת", "אביך", "ואת", "אמך", "זו", "בעל", "אמך", "וי\"ו", "יתירה", "לרבות", "את", "אחיך", "הגדול"]
def paragraph28 : List String := ["הני", "מילי", "מחיים", "אבל", "לאחר", "מיתה", "לא:"]

def words : List String := paragraph25 ++ paragraph26 ++ paragraph27 ++ paragraph28
abbrev honor118 (alive request : Bool) := (alive,alive || request)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 2 = ["של", "רבי"]) else
  if p = «yosef-hefni» then decide ((words.drop 29).take 2 = ["יוסף", "חפני"]) else
  if p = «shimon-efrati» then decide ((words.drop 31).take 2 = ["שמעון", "אפרתי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «yosef-hefni» = true ∧
     inPassage «shimon-efrati» = true ∧
     (words.drop 1).take 4 = ["בשעת", "פטירתו", "של", "רבי"] ∧
     (words.drop 14).take 3 = ["הזהרו", "בכבוד", "אמכם"] ∧
     (words.drop 29).take 10 = ["יוסף", "חפני", "שמעון", "אפרתי", "הם", "שמשוני", "בחיי", "והם", "ישמשוני", "במותי:"]) ∧
    ((paragraph25.drop 29).take 4 = ["יוסף","חפני","שמעון","אפרתי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «yosef-hefni» = true ∧
     inPassage «shimon-efrati» = true ∧
     (words.drop 67).take 5 = ["את", "אביך", "זו", "אשת", "אביך"] ∧
     (words.drop 83).take 7 = ["הני", "מילי", "מחיים", "אבל", "לאחר", "מיתה", "לא:"]) ∧
    ((honor118 a true).1 ≠ (honor118 a true).2 ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RebbisHouseholdAndTheLimitOfTheCommand
