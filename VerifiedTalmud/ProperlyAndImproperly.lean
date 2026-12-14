import VerifiedTalmud.Catalog
/-! 41b:11–14. A true flag marks an application made with the disqualifying intent of time. The flags record the explanation of Rava and the explanation of Rav Ashi. -/
namespace Talmud.ProperlyAndImproperly
open Catalog

def paragraph11 : List String := ["אמר", "רבי", "שמואל", "בר", "יצחק", "לעולם", "רבנן", "היא", "ומאי", "כתיקנן", "כתיקנן", "לפיגול"]
def paragraph12 : List String := ["והא", "מדקתני", "לפיכך", "אם", "נתן", "כולן", "כתיקנן", "ואחת", "שלא", "כתיקנן", "פסול", "ואין", "בו", "כרת", "מכלל", "דתיקנה", "להכשירה", "הוא", "דאתא"]
def paragraph13 : List String := ["אמר", "רבא", "מאי", "שלא", "כתיקנה", "חוץ", "למקומו", "רב", "אשי", "אמר", "שלא", "לשמו"]
def paragraph14 : List String := ["מכלל", "דכי", "לא", "עביד", "לה", "חוץ", "למקומו", "ושלא", "לשמו", "מחייב"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev piggul (withIntent : Bool) := withIntent
abbrev improper (outsidePlace notForSake : Bool) := outsidePlace || notForSake

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 2).take 3 = ["שמואל", "בר", "יצחק"]) else
  if p = «rava» then decide ((words.drop 31).take 3 = ["אמר", "רבא", "מאי"]) else
  if p = «rav-ashi» then decide ((words.drop 38).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 7 = ["לעולם", "רבנן", "היא", "ומאי", "כתיקנן", "כתיקנן", "לפיגול"]) ∧
    (piggul a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 36).take 7 = ["חוץ", "למקומו", "רב", "אשי", "אמר", "שלא", "לשמו"]) ∧
    (improper a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ProperlyAndImproperly
