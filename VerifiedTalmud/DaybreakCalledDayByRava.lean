import VerifiedTalmud.Catalog
/-! 20b:2–3. The flags are Rava’s reading, that the light or dark is only coming, and that it is complete. On his reading what becomes light is already called day. By the same reading, what becomes dark would be night, yet until the stars come out it is not night. Without that reading, an incomplete dusk is not night. -/
namespace Talmud.DaybreakCalledDayByRava
open Catalog

def paragraph2 : List String := ["וכולן", "שעשו", "משעלה", "עמוד", "השחר", "כשר:", "מנהני", "מילי", "אמר", "רבא", "דאמר", "קרא", "(בראשית", "א,", "ה)", "ויקרא", "אלהים", "לאור", "יום", "למאיר", "ובא", "קראו", "יום"]
def paragraph3 : List String := ["אלא", "מעתה", "ולחשך", "קרא", "לילה", "[למחשיך", "ובא", "קרא", "לילה]", "הא", "קיי\"ל", "דעד", "צאת", "הכוכבים", "לאו", "לילה", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev calledThus (ravaReading becoming complete : Bool) : Bool := complete || (ravaReading && becoming)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 4 = ["למאיר", "ובא", "קראו", "יום"]) ∧
    (calledThus true true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 6 = ["דעד", "צאת", "הכוכבים", "לאו", "לילה", "הוא"]) ∧
    (calledThus false true false = false ∧ calledThus true b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DaybreakCalledDayByRava
