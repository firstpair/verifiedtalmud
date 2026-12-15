import VerifiedTalmud.Catalog
/-! 60b:11–12. On Rav Yehuda’s account both formulations are disputed. True identifies from today and after death, false a condition. Treat the two suggested illustrative purposes as alternative editorial priorities. -/
namespace Talmud.WhyTeachTodayAndAfterDeath
open Catalog

def paragraph11 : List String := ["ולרב", "יהודה", "דאמר", "בעל", "מנת", "נמי", "פליגי", "אדמיפלגי", "במהיום", "ולאחר", "מיתה", "ניפלגי", "בעל", "מנת"]
def paragraph12 : List String := ["להודיעך", "כח", "דרבי", "דמהיום", "ולאחר", "מיתה", "נמי", "הרי", "זה", "גט", "וניפלגי", "בעל", "מנת", "להודיעך", "כח", "דרבנן", "כח", "דהיתירא", "עדיף"]

def words : List String := paragraph11 ++ paragraph12
abbrev chosenExample (preferPermission today : Bool) := decide (preferPermission = today)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["ולרב", "יהודה"]) else
  if p = «rabi» then decide ((words.drop 16).take 1 = ["דרבי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 7 = ["ולרב", "יהודה", "דאמר", "בעל", "מנת", "נמי", "פליגי"] ∧
     (words.drop 14).take 10 = ["להודיעך", "כח", "דרבי", "דמהיום", "ולאחר", "מיתה", "נמי", "הרי", "זה", "גט"]) ∧
    (chosenExample true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 24).take 9 = ["וניפלגי", "בעל", "מנת", "להודיעך", "כח", "דרבנן", "כח", "דהיתירא", "עדיף"]) ∧
    (chosenExample false t ≠ chosenExample true t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhyTeachTodayAndAfterDeath
