import VerifiedTalmud.Catalog
/-! 21a:9–11. A courtyard is derived from her hand, which acquires both with and against her will; a gift is acquired only with consent. The flags mark each. An agent for receiving a bill of divorce works only with her consent, yet it is valid. The first flag marks consent-only, the second validity. -/
namespace Talmud.GiftAndCourtyardAgainstHerWill
open Catalog

def paragraph9 : List String := ["אמר", "אביי", "מכדי", "חצר", "מהיכא", "איתרבי", "מידה"]
def paragraph10 : List String := ["מה", "ידה", "דאיתא", "בין", "מדעתה", "ובין", "בעל", "כורחה", "אף", "חצרה", "דאיתא", "בין", "מדעתה", "ובין", "בעל", "כורחה", "והא", "מתנה", "מדעתה", "איתא", "בעל", "כורחה", "ליתא"]
def paragraph11 : List String := ["מתקיף", "לה", "רב", "שימי", "בר", "אשי", "והא", "שליחות", "לקבלה", "דמדעתה", "איתא", "בעל", "כורחה", "ליתא", "וקא", "הוי", "שליח", "לקבלה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev derivedFromHand (worksWithConsent worksAgainstWill : Bool) := worksWithConsent && worksAgainstWill
abbrev shimiObjection (onlyWithConsent stillValid : Bool) := onlyWithConsent && stillValid

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "מכדי"]) else
  if p = «rav-shimi-b-ashi» then decide ((words.drop 30).take 6 = ["מתקיף", "לה", "רב", "שימי", "בר", "אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 23).take 7 = ["והא", "מתנה", "מדעתה", "איתא", "בעל", "כורחה", "ליתא"]) ∧
    (derivedFromHand c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 36).take 12 = ["והא", "שליחות", "לקבלה", "דמדעתה", "איתא", "בעל", "כורחה", "ליתא", "וקא", "הוי", "שליח", "לקבלה"]) ∧
    (shimiObjection true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.GiftAndCourtyardAgainstHerWill
