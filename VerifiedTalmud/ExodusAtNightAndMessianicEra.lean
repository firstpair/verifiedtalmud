import VerifiedTalmud.Catalog
/-! 12b:23–25. Only once ben Zoma expounded the verse; by day it was mentioned regardless. The first flag marks night, the second ben Zoma’s exposition. Ben Zoma: “the days” are days and “all” adds the nights; the Sages: “the days” are this world and “all” adds the messianic era. Word 1 is “the days of your life”, word 2 the added “all”. -/
namespace Talmud.ExodusAtNightAndMessianicEra
open Catalog

def paragraph23 : List String := ["מתני׳", "מזכירין", "יציאת", "מצרים", "בלילות", "א\"ר", "אלעזר", "בן", "עזריה", "הרי", "אני", "כבן", "שבעים", "שנה", "ולא", "זכיתי", "שתאמר", "יציאת", "מצרים", "בלילות", "עד", "שדרשה", "בן", "זומא"]
def paragraph24 : List String := ["שנא'", "(דברים", "טז,", "ג)", "למען", "תזכור", "את", "יום", "צאתך", "מארץ", "מצרים", "כל", "ימי", "חייך", "ימי", "חייך", "הימים", "כל", "ימי", "חייך", "הלילות"]
def paragraph25 : List String := ["וחכ\"א", "ימי", "חייך", "העוה\"ז", "כל", "להביא", "לימות", "המשיח:"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev mention (atNight benZomaTaught : Bool) : Bool := !atNight || benZomaTaught
abbrev reading (sages : Bool) (word : Nat) : String := if word = 1 then (if sages then "this world" else "days") else (if sages then "messianic era" else "nights")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 6).take 3 = ["אלעזר", "בן", "עזריה"]) else
  if p = «shimon-b-zoma» then decide ((words.drop 22).take 2 = ["בן", "זומא"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     (words.drop 14).take 10 = ["ולא", "זכיתי", "שתאמר", "יציאת", "מצרים", "בלילות", "עד", "שדרשה", "בן", "זומא"]) ∧
    (mention true z = z ∧ mention false z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     (words.drop 49).take 4 = ["כל", "להביא", "לימות", "המשיח:"]) ∧
    (reading true 2 = "messianic era" ∧ reading false 2 = "nights" ∧ reading false 1 = "days") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExodusAtNightAndMessianicEra
